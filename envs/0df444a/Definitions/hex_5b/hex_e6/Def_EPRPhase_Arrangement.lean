-- Prove2me | Definitions.hex_5b.hex_e6.Def_EPRPhase_Arrangement
-- name    : EPRPhase_Arrangement
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:49.756479+00:00
-- url     : https://prove2.me/theorems/5be67b55-5765-56b4-9257-a71874ab2c4c
-- title:
--   Arrangements of the energy levels of a symmetric 2-local term
-- statement:
--   §6, p. 19: the local term $K$ has one singlet and three indistinguishable triplet energy levels; an arrangement is a weak ordering (degeneracies allowed) of these four levels. A weak ordering of the levels $\{0,1,2,3\}$ ($0$ the singlet) is its rank function with image an initial segment $\{0,\dots,m\}$; two weak orderings are the same arrangement when they differ by a permutation of the triplet levels $1,2,3$.
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, §6, p. 19; Appendix D, p. 47

import Mathlib

/-!
# Arrangements of the energy levels of a symmetric 2-local term

Marwaha and Sud, arXiv:2604.13026v1, §6, p. 19: "The local term `K` is described by one singlet
energy level and three indistinguishable triplet energy levels. Let an arrangement of the energy
levels denote a weak-ordering (i.e. allowing degeneracies) of these energy levels." (Lemma 11 and
Appendix D, p. 47).

Conventions.
* The four levels are `Fin 4`: `0` is the singlet, `1, 2, 3` the triplets.
* A weak ordering of the four levels is given by its rank function `r : Fin 4 → Fin 4` whose image is
  an initial segment `{0, …, m}` (levels with equal rank are degenerate, a smaller rank is a lower
  level). Weak orderings and such rank functions are in bijection.
* Triplets are indistinguishable: two rank functions give the same arrangement when they differ by a
  permutation of `{1, 2, 3}` (a permutation of `Fin 4` fixing `0`). An arrangement is an equivalence
  class.
-/

namespace EPRPhase

/-- A weak ordering of the four energy levels, as a rank function with an initial-segment image. -/
def WeakOrderRank : Type :=
  {r : Fin 4 → Fin 4 // ∀ i : Fin 4, ∀ m : Fin 4, m < r i → ∃ j, r j = m}

/-- Two weak orderings differ by a relabelling of the three triplet levels. -/
def SameArrangement (r r' : WeakOrderRank) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ r'.1 = r.1 ∘ σ

/-- The arrangements of the energy levels: weak orderings up to permuting the triplets. -/
def Arrangement : Type := Quot SameArrangement

end EPRPhase


