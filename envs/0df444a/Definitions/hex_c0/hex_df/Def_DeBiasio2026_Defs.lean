-- Prove2me | Definitions.hex_c0.hex_df.Def_DeBiasio2026_Defs
-- name    : DeBiasio2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:01:21.83021+00:00
-- url     : https://prove2.me/theorems/c0df4528-3ab9-5f0a-988e-c0742cb664cd
-- title:
--   Equitable colorings, inner degree, edges across a cut, and the potential m e(A, A^c) - |A| |A^c|
-- statement:
--   IsEquitableColoring G k c says that c : V -> Fin k is a proper coloring of G (adjacent vertices get different colors) and that any two color classes differ in size by at most 1. degIn G A v is the number of neighbours of v inside the finset A. cut G A B is the number of ordered pairs (a, b) in A x B with a adjacent to b, that is e(A, B). potential G m A is the integer m e(A, A^c) - |A| |A^c|, the function Phi of Lemma 2.1.
-- source:
--   L. DeBiasio, A shortcut to the Hajnal-Szemeredi theorem, arXiv:2612.15724 (2026), Section 1 and Lemma 2.1

import Mathlib

/-!
# Definitions for DeBiasio (2026), "A shortcut to the Hajnal–Szemerédi theorem",
arXiv:2612.15724

Notation of the paper, for a finite simple graph `G` on the vertex type `V`:
* an equitable `k`-coloring is a proper coloring `c : V → Fin k` whose color classes have
  sizes differing by at most one (`IsEquitableColoring`);
* `degIn G A v` is the number of neighbours of `v` inside the vertex set `A`; for `v ∈ A`
  it is the degree of `v` in the induced subgraph `G[A]`;
* `cut G A B` is `e(A, B)`, the number of edges with one end in `A` and the other in `B`
  (for disjoint `A`, `B`);
* `potential G m A` is `Φ(A, Aᶜ) = m · e(A, Aᶜ) - |A| |Aᶜ|`, the potential of the
  bipartition `{A, Aᶜ}` (Lemma 2.1).
Independent sets are Mathlib's `SimpleGraph.IsIndepSet` and `Δ(G)` is
`SimpleGraph.maxDegree`.
-/

namespace DeBiasio2026

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An equitable `k`-coloring: a proper coloring with `k` colors in which the sizes of any
two color classes differ by at most one. -/
def IsEquitableColoring (G : SimpleGraph V) (k : ℕ) (c : V → Fin k) : Prop :=
  (∀ u v, G.Adj u v → c u ≠ c v) ∧
    ∀ i j : Fin k, (univ.filter (fun v => c v = i)).card ≤
      (univ.filter (fun v => c v = j)).card + 1

/-- The number of neighbours of `v` in `A`; the degree of `v` in `G[A]` when `v ∈ A`. -/
def degIn (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : V) : ℕ :=
  (A.filter (G.Adj v)).card

/-- `e(A, B)`: the number of pairs `(a, b) ∈ A × B` with `a` adjacent to `b`. -/
def cut (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card

/-- The potential `Φ(A, Aᶜ) = m · e(A, Aᶜ) - |A| |Aᶜ|` of the bipartition `{A, Aᶜ}`. -/
def potential (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (A : Finset V) : ℤ :=
  (m : ℤ) * (cut G A Aᶜ : ℤ) - (A.card : ℤ) * (Aᶜ.card : ℤ)

end DeBiasio2026


