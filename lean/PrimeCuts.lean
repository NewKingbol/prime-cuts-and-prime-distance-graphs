import Mathlib.Data.Nat.Prime.Basic

/-!
# Reflected prime-distance labels for generalized Petersen graphs

A vertex is a pair of an index modulo n and a Boolean: false denotes
the outer vertex v, true the inner vertex u. The two halves of the
index interval run in opposite directions. Inserting a full block at
each end shifts all old interior labels up by 13.
-/

namespace PrimeCut

/-- An oriented cut records both its length and the prime on the other side. -/
def Arc (m d : ℕ) : Prop := d < m ∧ d.Prime ∧ Nat.Prime (m-d)

theorem reflected {m d : ℕ} (h : Arc m d) : Arc m (m-d) := by
  obtain ⟨lt, p, q⟩ := h
  refine ⟨by have := p.two_le; omega, q, ?_⟩
  rw [Nat.sub_sub_self lt.le]
  exact p

theorem arc_iff_sum (m : ℕ) :
    (∃ d, Arc m d) ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = m := by
  constructor
  · rintro ⟨p, lt, hp, hq⟩
    exact ⟨p, m-p, hp, hq, by omega⟩
  · rintro ⟨p, q, hp, hq, rfl⟩
    exact ⟨p, by have := hq.two_le; omega, hp, by simpa using hq⟩

/-- Each pair of consecutive reflections translates by the difference of sums. -/
theorem alternating_sums (m n : ℕ) (lt : m < n) (x : ℕ → ℕ)
    (k : ℕ) (hk : 0 < k)
    (edges : ∀ i < k, x (2*i) + x (2*i+1) = m ∧ x (2*i+1) + x (2*i+2) = n) : x 0 < x (2*k) := by
  have step (i : ℕ) (hi : i < k) : x (2*i) < x (2*(i+1)) := by
    rw [show 2*(i+1) = 2*i+2 by omega]
    obtain ⟨a,b⟩ := edges i hi
    omega
  have increase (j : ℕ) (lo : 0 < j) (hi : j ≤ k) : x 0 < x (2*j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : j = 0
      · subst j
        exact step 0 hk
      exact Nat.lt_trans (ih (by omega) (by omega)) (step j hi)
  exact increase k hk (by omega)

#print axioms reflected
#print axioms arc_iff_sum
#print axioms alternating_sums

end PrimeCut

namespace PrimeCutPetersen

open PrimeCut

/-- The entries are in four runs of length k: left outer, left inner,
right outer, right inner. Each row is indexed by n modulo 2k. -/
def row : ℕ → ℕ → List ℕ
  | 2, 0 => [0, 2, 7, 4, 3, 5, 1, 10]
  | 2, 1 => [0, 11, 7, 4, 3, 5, 1, 2]
  | 2, 2 => [3, 5, 0, 12, 6, 8, 1, 11]
  | 2, _ => [0, 11, 7, 8, 3, 5, 10, 2]
  | _, 0 => [0, 5, 2, 7, 8, 4, 3, 6, 9, 1, 11, 12]
  | _, 1 => [2, 5, 10, 9, 8, 12, 0, 3, 6, 7, 1, 11]
  | _, 2 => [0, 11, 6, 2, 9, 4, 3, 10, 5, 1, 12, 7]
  | _, 3 => [1, 12, 9, 4, 7, 2, 3, 8, 11, 0, 5, 6]
  | _, 4 => [0, 3, 10, 2, 1, 12, 5, 8, 11, 7, 6, 9]
  | _, _ => [1, 4, 9, 8, 7, 12, 3, 0, 11, 10, 5, 6]

def slot (k r j : ℕ) (right inner : Bool) : ℕ :=
  let start := (if right then 2 * k else 0) + (if inner then k else 0)
  13 * (j / k) + (row k r).getD (start + j % k) 0

def pivot (n : ℕ) := n / 2

def pattern (n k i : ℕ) (inner : Bool) : ℕ :=
  let r := n % (2 * k)
  if i < pivot n then slot k r i false inner
  else slot k r (n - 1 - i) true inner

/-- For n = 5, steps 2 and 3 give the same undirected inner edges. -/
def label (n k i : ℕ) (inner : Bool) : ℕ :=
  if n = 5 then pattern 5 2 i inner else pattern n k i inner

def gap (x y : ℕ) := ((x : ℤ) - y).natAbs

def palette (d : ℕ) : Prop := d ∈ [2, 3, 5, 7, 11, 13]

instance (d : ℕ) : Decidable (palette d) := by unfold palette; infer_instance

/-- The two ends of each cut are primes. Both orientations are allowed. -/
theorem is_cut {d : ℕ} (hd : palette d) :
    d.Prime ∧ ∃ m ∈ [5, 18], d < m ∧ Nat.Prime (m - d) := by
  simp [palette] at hd
  rcases hd with h|h|h|h|h|h <;> subst d
  · exact ⟨by decide, 5, by decide⟩
  · exact ⟨by decide, 5, by decide⟩
  all_goals exact ⟨by decide, 18, by decide⟩

/-- Edges from one ring to the other are spokes. -/
def step (k : ℕ) (b c : Bool) : ℕ :=
  if b = c then (if b then k else 1) else 0

def Valid (n k : ℕ) : Prop :=
  (∀ i j : Fin n, ∀ b c : Bool, label n k i b = label n k j c → i = j ∧ b = c) ∧
  (∀ i : Fin n, ∀ b c : Bool,
    palette (gap (label n k i b) (label n k ((i.val + step k b c) % n) c)))

instance (n k : ℕ) : Decidable (Valid n k) := by unfold Valid; infer_instance

set_option maxHeartbeats 2000000 in
private theorem base_two (n : ℕ) (lo : 5 ≤ n) (hi : n < 12) : Valid n 2 := by
  have check : ∀ m : Fin 12, 5 ≤ m.val → Valid m.val 2 := by decide +kernel
  exact check ⟨n, hi⟩ lo

set_option maxHeartbeats 3000000 in
private theorem base_three (n : ℕ) (lo : 5 ≤ n) (hi : n < 18) : Valid n 3 := by
  have check : ∀ m : Fin 18, 5 ≤ m.val → Valid m.val 3 := by decide +kernel
  exact check ⟨n, hi⟩ lo

private theorem rise (k r j : ℕ) (right inner : Bool) (hk : k = 2 ∨ k = 3) :
    slot k r (j + k) right inner = slot k r j right inner + 13 := by
  simp only [slot]
  have hd : (j+k)/k = j/k + 1 := by rcases hk with rfl|rfl <;> omega
  have hm : (j+k)%k = j%k := by rcases hk with rfl|rfl <;> omega
  rw [hd, hm]
  omega

private theorem first (k r j : ℕ) (right inner : Bool) (hk : k = 2 ∨ k = 3)
    (hr : r < 2*k) (hj : j < k) : slot k r j right inner < 13 := by
  have check : ∀ k : Fin 4, ∀ r : Fin 6, ∀ j : Fin 3, ∀ b c : Bool,
      (k.val = 2 ∨ k.val = 3) → r.val < 2*k.val → j.val < k.val →
      slot k r j b c < 13 := by decide +kernel
  exact check ⟨k, by omega⟩ ⟨r, by omega⟩ ⟨j, by omega⟩ right inner hk hr hj

private theorem front {n k i : ℕ} (hk : k = 2 ∨ k = 3) (hn : 4*k ≤ n)
    (hi : i < 2*k) (b : Bool) :
    label (n+2*k) k i b = label n k i b := by
  have hp : i < pivot n ∧ i < pivot (n+2*k) := by
    unfold pivot
    omega
  have hr : (n+2*k)%(2*k) = n%(2*k) := Nat.add_mod_right _ _
  simp only [label, ite_eq_right (show n+2*k ≠ 5 by omega), ite_eq_right (show n ≠ 5 by omega),
    pattern, ite_eq_left hp.1, ite_eq_left hp.2, hr]

private theorem back {n k i : ℕ} (hk : k = 2 ∨ k = 3) (hn : 4*k ≤ n)
    (hi : n ≤ i) (b : Bool) :
    label (n+2*k) k i b = label n k (i-2*k) b := by
  have hp : ¬i-2*k < pivot n ∧ ¬i < pivot (n+2*k) := by
    unfold pivot
    omega
  have hr : (n+2*k)%(2*k) = n%(2*k) := Nat.add_mod_right _ _
  have ht : n+2*k-1-i = n-1-(i-2*k) := by omega
  simp only [label, ite_eq_right (show n+2*k ≠ 5 by omega), ite_eq_right (show n ≠ 5 by omega),
    pattern, ite_eq_right hp.1, ite_eq_right hp.2, hr, ht]

private theorem middle {n k i : ℕ} (hk : k = 2 ∨ k = 3) (hn : 4*k ≤ n)
    (hi : k ≤ i) (ht : i < n+k) (b : Bool) :
    label (n+2*k) k i b = label n k (i-k) b + 13 := by
  have hp : i < pivot (n+2*k) ↔ i-k < pivot n := by
    unfold pivot
    omega
  have hr : (n+2*k)%(2*k) = n%(2*k) := Nat.add_mod_right _ _
  simp only [label, ite_eq_right (show n+2*k ≠ 5 by omega), ite_eq_right (show n ≠ 5 by omega),
    pattern, hp, hr]
  split
  · simpa only [Nat.sub_add_cancel hi] using rise k (n%(2*k)) (i-k) false b hk
  · rw [show n+2*k-1-i = n-1-(i-k)+k by omega, rise _ _ _ _ _ hk]

private theorem bottom {n k i : ℕ} (hk : k = 2 ∨ k = 3) (hn : 4*k ≤ n)
    (hi : i < k ∨ n+k ≤ i) (b : Bool) :
    label (n+2*k) k i b < 13 := by
  have hr : (n+2*k)%(2*k) < 2*k := Nat.mod_lt _ (by omega)
  simp only [label, ite_eq_right (show n+2*k ≠ 5 by omega), pattern]
  split
  · apply first _ _ _ _ _ hk hr
    unfold pivot at *
    omega
  · apply first _ _ _ _ _ hk hr
    unfold pivot at *
    omega

private theorem cap {n k i : ℕ} (hk : k = 2 ∨ k = 3) (hn : 4*k ≤ n)
    (hi : i < k ∨ n+k ≤ i) (b : Bool) :
    label (n+2*k) k i b = label n k (if i < k then i else i-2*k) b := by
  split
  · exact front hk hn (by omega) b
  · exact back hk hn (by omega) b

private theorem gap_shift (x y : ℕ) : gap (x+13) (y+13) = gap x y := by
  unfold gap
  congr 1
  omega

/-- There are three types of edge: one in the middle, one at the
beginning, or one at the end (possibly going around the circle). -/
private theorem lift_edge {n k i : ℕ} (hk : k = 2 ∨ k = 3) (hn : 4*k ≤ n)
    (hi : i < n+2*k) (h : Valid n k) (b c : Bool) :
    palette (gap (label (n+2*k) k i b)
      (label (n+2*k) k ((i + step k b c) % (n+2*k)) c)) := by
  let d := step k b c
  have hd : d ≤ k := by
    unfold d step
    split_ifs <;> omega
  have old (j : ℕ) (hj : j < n) :
      palette (gap (label n k j b) (label n k ((j+d)%n) c)) := h.2 ⟨j, hj⟩ b c
  change palette (gap _ (label _ _ ((i+d)%(n+2*k)) c))
  by_cases start : i < k
  · have ho := old i (by omega)
    rw [Nat.mod_eq_of_lt (by omega : i+d < n)] at ho
    rw [Nat.mod_eq_of_lt (by omega : i+d < n+2*k),
      front hk hn (by omega : i < 2*k), front hk hn (by omega : i+d < 2*k)]
    exact ho
  by_cases mid : i+d < n+k
  · have ho := old (i-k) (by omega)
    rw [Nat.mod_eq_of_lt (by omega : i-k+d < n)] at ho
    rw [Nat.mod_eq_of_lt (by omega : i+d < n+2*k),
      middle hk hn (by omega : k ≤ i) (by omega),
      middle hk hn (by omega : k ≤ i+d) mid, gap_shift, show i+d-k = i-k+d by omega]
    exact ho
  have ho := old (i-2*k) (by omega)
  rw [back hk hn (by omega : n ≤ i)]
  by_cases last : i+d < n+2*k
  · rw [Nat.mod_eq_of_lt (by omega : i-2*k+d < n)] at ho
    rw [Nat.mod_eq_of_lt last, back hk hn (by omega : n ≤ i+d),
      show i+d-2*k = i-2*k+d by omega]
    exact ho
  rw [Nat.mod_eq_sub_mod (by omega : i-2*k+d ≥ n),
    Nat.mod_eq_of_lt (by omega : i-2*k+d-n < n)] at ho
  rw [Nat.mod_eq_sub_mod (by omega : i+d ≥ n+2*k),
    Nat.mod_eq_of_lt (by omega : i+d-(n+2*k) < n+2*k),
    front hk hn (by omega : i+d-(n+2*k) < 2*k),
    show i+d-(n+2*k) = i-2*k+d-n by omega]
  exact ho

private theorem extend {n k : ℕ} (hk : k = 2 ∨ k = 3) (hn : 4*k ≤ n)
    (h : Valid n k) : Valid (n+2*k) k := by
  refine ⟨?_, fun i => lift_edge hk hn i.isLt h⟩
  intro i j b c eq
  have old (x y : ℕ) (hx : x < n) (hy : y < n)
      (e : label n k x b = label n k y c) : x = y ∧ b = c := by
    obtain ⟨e₁, e₂⟩ := h.1 ⟨x, hx⟩ ⟨y, hy⟩ b c e
    exact ⟨congrArg Fin.val e₁, e₂⟩
  by_cases left : i.val < k ∨ n+k ≤ i.val
  · have il := bottom hk hn left b
    by_cases right : j.val < k ∨ n+k ≤ j.val
    · rw [cap hk hn left, cap hk hn right] at eq
      obtain ⟨e, bc⟩ := old _ _ (by split <;> omega) (by split <;> omega) eq
      refine ⟨Fin.ext ?_, bc⟩
      split_ifs at e <;> omega
    · rw [middle hk hn (by omega : k ≤ j.val) (by omega)] at eq
      omega
  rw [middle hk hn (by omega : k ≤ i.val) (by omega)] at eq
  by_cases right : j.val < k ∨ n+k ≤ j.val
  · have jl := bottom hk hn right c
    omega
  rw [middle hk hn (by omega : k ≤ j.val) (by omega)] at eq
  obtain ⟨e, bc⟩ := old (i.val-k) (j.val-k) (by omega) (by omega) (Nat.add_right_cancel eq)
  exact ⟨Fin.ext (by omega), bc⟩

theorem valid (n k : ℕ) (hn : 5 ≤ n) (hk : k = 2 ∨ k = 3) : Valid n k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases big : 6*k ≤ n
    · have h := extend (n := n-2*k) hk (by omega) (ih (n-2*k) (by omega) (by omega))
      rw [Nat.sub_add_cancel (by omega : 2*k ≤ n)] at h
      exact h
    rcases hk with rfl|rfl
    · exact base_two n hn (by omega)
    · exact base_three n hn (by omega)

/-- The vertex set of P(n,k) consists of two rings, each of size n. -/
abbrev Vertex (n : ℕ) := Fin n × Bool

def labeling (n k : ℕ) (v : Vertex n) : ℤ := label n k v.1 v.2

def advance {n : ℕ} (i : Fin n) (d : ℕ) : Fin n :=
  ⟨(i.val + d) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The three edge families, in order: outer cycle, spoke, inner jump. -/
def PrimeLabeling (n k : ℕ) (f : Vertex n → ℤ) : Prop :=
  Function.Injective f ∧ ∀ i : Fin n,
    Nat.Prime ((f (i, false) - f (advance i 1, false)).natAbs) ∧
    Nat.Prime ((f (i, false) - f (i, true)).natAbs) ∧
    Nat.Prime ((f (i, true) - f (advance i k, true)).natAbs)

theorem reflected_labeling (n k : ℕ) (hn : 5 ≤ n) (hk : k = 2 ∨ k = 3) :
    PrimeLabeling n k (labeling n k) := by
  obtain ⟨inj, edges⟩ := valid n k hn hk
  constructor
  · rintro ⟨i, b⟩ ⟨j, c⟩ eq
    have same : label n k i b = label n k j c := Int.ofNat_inj.mp eq
    obtain ⟨rfl, rfl⟩ := inj i j b c same
    rfl
  · intro i
    have spoke := edges i false true
    change palette (gap _ (label n k ((i.val + 0) % n) true)) at spoke
    rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt] at spoke
    exact ⟨(is_cut (edges i false false)).1, (is_cut spoke).1,
      (is_cut (edges i true true)).1⟩

/-- Conjecture 1 of Parthiban, Samdanielthompson, Pir and Ul Haq (2019). -/
theorem conjecture_one (n : ℕ) (hn : 5 ≤ n) :
    ∃ f : Vertex n → ℤ, PrimeLabeling n 2 f :=
  ⟨_, reflected_labeling n 2 hn (.inl rfl)⟩

/-- Conjecture 2, with the parity restriction on n removed. -/
theorem conjecture_two (n : ℕ) (hn : 5 ≤ n) :
    ∃ f : Vertex n → ℤ, PrimeLabeling n 3 f :=
  ⟨_, reflected_labeling n 3 hn (.inr rfl)⟩

theorem two_circles (n k : ℕ) (hn : 5 ≤ n) (hk : k = 2 ∨ k = 3) :
    Function.Injective (labeling n k) ∧ ∀ i : Fin n, ∀ b c : Bool,
      ∃ m ∈ [5, 18], Arc m
        ((labeling n k (i,b) - labeling n k (advance i (step k b c),c)).natAbs) := by
  refine ⟨(reflected_labeling n k hn hk).1, ?_⟩
  intro i b c
  obtain ⟨p, m, hm, lt, q⟩ := is_cut ((valid n k hn hk).2 i b c)
  exact ⟨m, hm, lt, p, q⟩

set_option maxHeartbeats 2000000 in
/-- A 13-term progression invariant under reflection about 365303. -/
private theorem progression (t : ℕ) (ht : t ≤ 12) : Nat.Prime (4943 + 60060*t) := by
  have check : ∀ i : Fin 13, Nat.minFac (4943 + 60060*i.val) = 4943 + 60060*i.val := by
    decide +kernel
  apply Nat.prime_def_minFac.mpr
  exact ⟨by omega, check ⟨t, by omega⟩⟩

/-- One column per spoke, read from the two ends of the index interval. -/
def column {n : ℕ} (i : Fin n) : ℕ :=
  if 2*i.val < n then 2*i.val else 2*(n-1-i.val)+1

def color {n : ℕ} (v : Vertex n) : ℕ :=
  (v.1.val + (if v.2 then 1 else 0)) % 2

def single {n : ℕ} (v : Vertex n) : ℤ :=
  60060 * (column v.1 : ℤ) + 365303 * (color v : ℤ)

private theorem single_injective (n : ℕ) : Function.Injective (@single n) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ eq
  change 60060 * (column i : ℤ) + 365303 * (color (i,b) : ℤ) =
    60060 * (column j : ℤ) + 365303 * (color (j,c) : ℤ) at eq
  have left : color (i,b) < 2 := Nat.mod_lt _ (by decide)
  have right : color (j,c) < 2 := Nat.mod_lt _ (by decide)
  have col : column i = column j := by omega
  have ij : i = j := by
    apply Fin.ext
    unfold column at col
    split_ifs at col <;> omega
  subst j
  have same : color (i,b) = color (i,c) := by omega
  cases b <;> cases c <;> simp [color] at same ⊢ <;> omega

private theorem reflected_arc {x y : ℕ} (a : x ≤ y+6) (b : y ≤ x+6) :
    Arc 730606 ((60060*(x : ℤ) + 365303 - 60060*(y : ℤ)).natAbs) := by
  have p := progression (x+6-y) (by omega)
  have q := progression (y+6-x) (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · convert p using 1
    omega
  · convert q using 1
    omega

private theorem close_columns {n : ℕ} (i : Fin n) (d : ℕ) (hd : d ≤ 3) (hn : 6 ≤ n) :
    column i ≤ column (advance i d) + 6 ∧ column (advance i d) ≤ column i + 6 := by
  have index : (advance i d).val = (i.val+d)%n := rfl
  unfold column
  by_cases h : i.val + d < n
  · rw [Nat.mod_eq_of_lt h] at index
    split_ifs <;> omega
  rw [Nat.mod_eq_sub_mod (by omega : i.val+d ≥ n),
    Nat.mod_eq_of_lt (by omega : i.val+d-n < n)] at index
  split_ifs <;> omega

private theorem alternating {n : ℕ} (hn : 6 ≤ n) (he : n % 2 = 0) (i : Fin n) (b c : Bool) :
    color (i,b) ≠ color (advance i (step 3 b c),c) := by
  let d := step 3 b c
  have hd : d ≤ 3 := by unfold d step; split_ifs <;> omega
  have parity : (i.val+d)%n%2 = (i.val+d)%2 := by
    by_cases h : i.val+d < n
    · rw [Nat.mod_eq_of_lt h]
    rw [Nat.mod_eq_sub_mod (by omega : i.val+d ≥ n), Nat.mod_eq_of_lt (by omega : i.val+d-n < n)]
    omega
  cases b <;> cases c <;> simp [color, advance, d, step] at parity ⊢ <;> omega

/-- For even n, the whole jump-three family uses the same single circumference. -/
theorem one_circle_three (n : ℕ) (hn : 6 ≤ n) (he : n % 2 = 0) :
    ∃ f : Vertex n → ℤ, Function.Injective f ∧ ∀ i : Fin n, ∀ b c : Bool,
      Arc 730606 ((f (i,b) - f (advance i (step 3 b c),c)).natAbs) := by
  refine ⟨single, single_injective n, ?_⟩
  intro i b c
  let j := advance i (step 3 b c)
  obtain ⟨a, z⟩ := close_columns i (step 3 b c) (by unfold step; split_ifs <;> omega) hn
  have opp : color (i,b) ≠ color (j,c) := alternating hn he i b c
  have left : color (i,b) < 2 := Nat.mod_lt _ (by decide)
  have right : color (j,c) < 2 := Nat.mod_lt _ (by decide)
  change Arc 730606 ((60060 * (column i : ℤ) + 365303 * (color (i,b) : ℤ) -
    (60060 * (column j : ℤ) + 365303 * (color (j,c) : ℤ))).natAbs)
  by_cases h : color (i,b) = 1
  · rw [h, show color (j,c) = 0 by omega]
    simpa using reflected_arc a z
  · rw [show color (i,b) = 0 by omega, show color (j,c) = 1 by omega]
    convert reflected_arc z a using 1
    dsimp [j]
    omega

#print axioms is_cut
#print axioms valid
#print axioms reflected_labeling
#print axioms conjecture_one
#print axioms conjecture_two
#print axioms two_circles
#print axioms one_circle_three

end PrimeCutPetersen

namespace PrimeCutBooks

/-- A book consists of a spine and common neighbours of its endpoints.
Only the hub, translated to zero, is shared by distinct books. -/
def Near (x y : ℤ) : Prop := Nat.Prime (x-y).natAbs

theorem two_of_same_parity {x y : ℤ} (h : Near x y) (he : x % 2 = y % 2) :
    x = y - 2 ∨ x = y + 2 := by
  rcases Nat.Prime.eq_two_or_odd h with h | h <;> omega

theorem two_slots {x u v w : ℤ}
    (hu : Near u x) (hv : Near v x) (hw : Near w x)
    (eu : u % 2 = x % 2) (ev : v % 2 = x % 2) (ew : w % 2 = x % 2) :
    u = v ∨ u = w ∨ v = w := by
  have a := two_of_same_parity hu eu
  have b := two_of_same_parity hv ev
  have c := two_of_same_parity hw ew
  omega

/-- The four vertices in the branch are the other spine endpoint
and any three distinct pages. -/
def Branch (b : Fin 4 → ℤ) : Prop :=
  Function.Injective b ∧ (∀ i, Near (b i) 0) ∧ (∀ i, i ≠ 0 → Near (b i) (b 0))

theorem branch_slot {b : Fin 4 → ℤ} (h : Branch b) :
    ∃ i, b i = -2 ∨ b i = 2 := by
  by_contra! bad
  have odd (i : Fin 4) : b i % 2 = 1 := by
    have s := bad i
    have d := two_of_same_parity (h.2.1 i)
    omega
  have one := odd 1
  have two := odd 2
  have three := odd 3
  have zero := odd 0
  have eq := two_slots (h.2.2 1 (by decide)) (h.2.2 2 (by decide)) (h.2.2 3 (by decide))
    (by omega) (by omega) (by omega)
  rcases eq with e | e | e <;> have := h.1 e <;> revert this <;> decide

/-- Three branches with disjoint labels cannot share a hub. -/
theorem three_books (f : Fin 3 → Fin 4 → ℤ) (h : ∀ j, Branch (f j))
    (disjoint : ∀ j k, j ≠ k → ∀ i l, f j i ≠ f k l) : False := by
  obtain ⟨a, ha⟩ := branch_slot (h 0)
  obtain ⟨b, hb⟩ := branch_slot (h 1)
  obtain ⟨c, hc⟩ := branch_slot (h 2)
  have ab := disjoint 0 1 (by decide) a b
  have ac := disjoint 0 2 (by decide) a c
  have bc := disjoint 1 2 (by decide) b c
  omega

#print axioms two_of_same_parity
#print axioms two_slots
#print axioms branch_slot
#print axioms three_books

end PrimeCutBooks
