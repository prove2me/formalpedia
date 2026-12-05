-- Prove2me | Definitions.hex_49.hex_4a.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy1
-- name    : WeilConjectures_HigherDirectImage_CurveFibrePicHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:10:33.178955+00:00
-- url     : https://prove2.me/theorems/494a044c-f59b-59e8-a55b-fb9a7b2fd19a
-- title:
--   The order of $H^1(X,\mu_\ell)$
-- statement:
--   For a curve of genus $g$ over an algebraically closed field and $\ell$ a prime invertible in $k$, $\#H^1(X,\mu_\ell)=\ell^{2g}$.
--
--   **Formalization Note.** This file uses the separately published statement `AlgebraicCurve.Pic0.natCard_torsion_prime_eq_pow_two_mul_genusFF_of_natCast_ne_zero` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 69.1 (tag 03RQ), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_b8.hex_20.Thm_AlgebraicCurve_Pic0_natCard_torsion_prime_eq_pow_two_mul_genusFF_of_natCast_ne_zero
import Definitions.hex_e9.hex_ba.Def_WeilConjectures_Etale_CurveCohomologyHeavy2
import Definitions.hex_75.hex_8e.Def_WeilConjectures_HigherDirectImage_CurveFibrePic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The order of $H^1(X,\mu_\ell)$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale AlgebraicCurve

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib

set_option backward.isDefEq.respectTransparency.types false

section Curve

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

theorem natCard_H1mu (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    Nat.card ((mu X ℓ).H 1) = ℓ ^ (2 * curveGenus c) := by
  letI := ffAlg c
  haveI := hasPrincipalDivisors_ff c
  haveI := WeilConjectures.isCurveOver_functionField c
  have hℓ0 := (Fact.out : ℓ.Prime).ne_zero
  have : NeZero ℓ := ⟨hℓ0⟩
  rw [Nat.card_congr ((H1muEquivPic c ℓ hℓ).trans (Curve.torsPicEquiv ℓ hℓ0).symm).toEquiv,
    Curve.tors_eq_torsion]
  exact Pic0.natCard_torsion_prime_eq_pow_two_mul_genusFF_of_natCast_ne_zero k X.functionField
    (exists_transcendental_finiteDimensional c) ℓ hℓ

end Curve

variable {A : Type} [CommRing A] (D : ElemFibData A)
  [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]

end WeilConjectures.HigherDirectImage.Curve


