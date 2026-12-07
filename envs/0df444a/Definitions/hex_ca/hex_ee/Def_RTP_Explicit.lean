-- Prove2me | Definitions.hex_ca.hex_ee.Def_RTP_Explicit
-- name    : RTP_Explicit
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T13:25:35.798287+00:00
-- url     : https://prove2.me/theorems/caeeb01b-c532-52a7-980d-fdc2cd6a471e
-- title:
--   The explicit Frankl–Wilson-type disjointness graph on 3-element subsets
-- statement:
--   The explicit Ramsey-type construction of the mission: `RTP.franklWilsonGraph m` is the simple graph whose vertices are the 3-element subsets of `Fin m` (the subtype `{S : Finset (Fin m) // S.card = 3}`) and whose edges join exactly the pairwise **disjoint** subsets.
--
--   Cliques in this graph are pairwise-disjoint families of 3-sets — each member consumes three points, so there are at most `m / 3` of them. Independent sets are pairwise-intersecting families of 3-sets, bounded by the Erdős–Ko–Rado theorem at $\binom{m-1}{2}$ when `m ≥ 6`. The construction is uniform in `m` and its adjacency relation is decidable — the "explicit" ingredient that distinguishes it from Erdős's probabilistic graphs.
-- source:
--   P. Frankl and R. M. Wilson, "Intersection theorems with geometric consequences", Combinatorica 1 (1981), 357-368, https://doi.org/10.1007/BF02579357. — explicit (deterministically constructible) Ramsey-type graphs from intersection theorems.

import Mathlib

namespace RTP

/-- The explicit Ramsey-type graph of Frankl-Wilson type on the 3-element subsets of
`Fin m`: two such subsets are adjacent exactly when they are disjoint. Cliques are
pairwise-disjoint families (bounded by `m / 3` since each member consumes three points)
and independent sets are pairwise-intersecting families (bounded by the Erdős-Ko-Rado
value $\binom{m-1}{2}$ for `6 ≤ m`). -/
def franklWilsonGraph (m : ℕ) : SimpleGraph {S : Finset (Fin m) // S.card = 3} where
  Adj A B := Disjoint A.val B.val
  symm.symm A B h := Disjoint.symm h
  loopless.irrefl A h := by
    have hC : (A.val).card = 3 := A.property
    have hA : A.val = ∅ := (Finset.disjoint_self_iff_empty A.val).mp h
    rw [hA] at hC
    simp at hC

end RTP


