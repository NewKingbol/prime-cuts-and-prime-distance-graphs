# Prime cuts on circles and prime-distance graphs

**New Kingbol**  
Preprint, 2026

This repository develops a circle model for prime cuts and applies it to prime-distance labelings of generalized Petersen graphs.

## Results

- A prime cut is a decomposition `M = p + q` into two primes. The associated gap graph is a circulant graph. Unequal decompositions give Hamilton cycles, and equal decompositions give perfect matchings.
- For every `n >= 5`, the generalized Petersen graphs `P(n,2)` and `P(n,3)` have an injective labeling whose edge lengths lie in `{2, 3, 5, 7, 11, 13}`. These lengths come from the fixed circumferences `5` and `18`.
- The `P(n,3)` result covers every order `n >= 5`, strengthening the original odd-order conjecture.
- The minimum circumference count is exact in these families. `P(n,2)` and odd `P(n,3)` need two. Even `P(n,3)` needs one, and the explicit circumference `730606` works for every even order `n >= 6`.
- Three published prime-distance graph conjectures are addressed in the manuscript. The distinct-label conjecture is proved by a counting argument. A complete-multipartite interpretation of another conjecture yields a local obstruction, while an ambiguity in its stated replacement graph is recorded. A noncomplete graph with unique limit graph `K_r` gives a counterexample to the stated limit-graph conjecture for `r >= 5`.

The two Petersen conjectures were posed in the 2019 paper by Parthiban, Samdanielthompson, Pir and Ul Haq. The 2024 survey and the original graph-theory sources are listed in the bibliography.

## Formal verification

The file [`lean/PrimeCuts.lean`](lean/PrimeCuts.lean) contains the reflected Petersen construction, the fixed one-circle construction for even `P(n,3)`, the prime-cut equivalence, an alternating-sums lemma, and the local exceptional-length obstruction.

```powershell
lake exe cache get
lake env lean -DwarningAsError=true lean/PrimeCuts.lean
```

The source prints axiom dependencies for fourteen declarations. The final check reports only `propext`, `Classical.choice`, and `Quot.sound`.

The Lean file formalizes the explicit arithmetic constructions and the local obstruction. The circle-wall, bandwidth, graph-counting, limit-graph, and minimum-circumference arguments in the manuscript remain written proofs and are not claimed to be fully formalized in Lean.

## Build the paper

```powershell
tectonic --outdir build paper/prime-cuts-and-prime-distance-graphs.tex
```

The generated PDF is [`paper/prime-cuts-and-prime-distance-graphs.pdf`](paper/prime-cuts-and-prime-distance-graphs.pdf).

## Scope

This work does not claim a proof of the binary Goldbach conjecture. It uses prime-cut geometry to prove the stated prime-distance graph results and records the remaining Goldbach question separately.

The manuscript was prepared with assistance from OpenAI Codex, model `gpt-6.3-astra`, for exploration, formalization, and editing. Mathematical claims and literature priority should be checked independently.
