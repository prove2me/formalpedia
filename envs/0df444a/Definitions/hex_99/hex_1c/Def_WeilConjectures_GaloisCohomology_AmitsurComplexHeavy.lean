-- Prove2me | Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
-- name    : WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:55:28.193284+00:00
-- url     : https://prove2.me/theorems/991c14f9-056f-5465-ad4e-70cca0050d3b
-- title:
--   Exactness of the units of the Amitsur complex for a norm class
-- statement:
--   Let $C$ be a norm class of fields (`NormClass C`), $B/A$ a finite Galois extension with $C(A)$, and $n\in\mathbb N$. If $c\in R_{n+1}^\times$ satisfies $\texttt{dU}(c)=1$, then $c=\texttt{dU}(b)$ for some $b\in R_n^\times$ (`dU_exact`): the vanishing of $H^{n+1}(\operatorname{Gal}(B/A),B^\times)$, read on the Amitsur complex.
--
--   **Formalization Note.** Companion file of `WeilConjectures_GaloisCohomology_AmitsurComplex`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. It reads J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Proposition 13.6, proof of (b), p. 87. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_94.hex_30.Def_WeilConjectures_GaloisCohomology_VanishingHeavy2
import Definitions.hex_c8.hex_87.Def_WeilConjectures_GaloisCohomology_AmitsurComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Exactness of the units of the Amitsur complex for a norm class -/

noncomputable section

open CategoryTheory Limits

namespace WeilConjectures.GaloisCohomology

variable (A B : Type) [Field A] [Field B] [Algebra A B]

open Additive

theorem dU_exact {C : ∀ (K : Type) [Field K], Prop} (hC : NormClass C) [FiniteDimensional A B]
    [IsGalois A B] (hA : C A) (n : ℕ) (c : Additive (Rn A B (n + 1))ˣ) (hc : dU A B (n + 1) c = 0) :
    ∃ b, dU A B n b = c := by
  have hx : (inhomogeneousCochains.d (Rep.ofAlgebraAutOnUnits A B) (n + 1)).hom
      (unitsCochainEquiv A B (n + 1) c) = 0 := by
    rw [← unitsCochainEquiv_dU, hc, map_zero]
  obtain ⟨y, hy⟩ := exists_d_eq_of_isZero _ n
    (isZero_groupCohomology_units hC A B hA n) _ hx
  refine ⟨(unitsCochainEquiv A B n).symm y, ?_⟩
  apply (unitsCochainEquiv A B (n + 1)).injective
  rw [unitsCochainEquiv_dU, AddEquiv.apply_symm_apply, hy]

end WeilConjectures.GaloisCohomology


