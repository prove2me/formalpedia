-- Prove2me | Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement
-- name    : PrimeSpectrum_CodimensionTwoOpenComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:14.786908+00:00
-- url     : https://prove2.me/theorems/83e6f6a3-c4d6-5887-98b7-f48d6fcd3956
-- title:
--   Open subsets of $\operatorname{Spec}A$ with complement of codimension at least two
-- statement:
--   For a commutative ring $A$ and an open subset $V\subseteq\operatorname{Spec}A$, `PrimeSpectrum.ComplementCodimAtLeastTwo V` states that every prime $\mathfrak p\notin V$ has height $\operatorname{ht}\mathfrak p\ge 2$. No regularity or normality of $A$ is assumed.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, §7, proof of Theorem 7.7, step 2 (the complement of the regular locus has codimension at least 2), p. 79 (PDF p. 95). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Open subsets of $\operatorname{Spec}A$ with complement of codimension at least two -/

set_option autoImplicit false

universe u

/-- Every prime ideal outside the open set `V` has height at least two. -/
def PrimeSpectrum.ComplementCodimAtLeastTwo
    {A : Type u} [hA : CommRing A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A)) : Prop :=
  ∀ p : PrimeSpectrum A, p ∉ V → 2 ≤ p.asIdeal.height


