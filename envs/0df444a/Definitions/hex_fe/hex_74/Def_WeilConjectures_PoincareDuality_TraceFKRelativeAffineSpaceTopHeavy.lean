-- Prove2me | Definitions.hex_fe.hex_74.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineSpaceTopHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKRelativeAffineSpaceTopHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-04T00:15:43.520227+00:00
-- url     : https://prove2.me/theorems/fe744152-8089-55c8-a17c-cfc3ad565ff3
-- title:
--   The top level of relative affine space
-- statement:
--   `relativeAffineSpaceTop`: the compatible system $R^{2d}\pi_!\Lambda_\nu\cong\Lambda_\nu$ for $\mathbb A^d_A\to\operatorname{Spec}A$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry
import Definitions.hex_16.hex_4d.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffinePointHeavy
import Definitions.hex_16.hex_c6.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineStepHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The top level of relative affine space -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

namespace WeilConjectures.PoincareDuality.TraceFK

/-- The compatible system `R^{2d}π_! Λ_ν ≅ Λ_ν` for relative affine space. -/
def relativeAffineSpaceTop (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (d : ℕ)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p) :
    CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin d) A))) ⋙
        RfShriek.higher C.j C.p (2 * d) ≅ CurveTr.Dsh ℓ (Spec (.of A)) := by
  induction d with
  | zero =>
    let e := relativePolynomialZeroIso A
    have h : (e.hom ≫ C.j) ≫ C.p = 𝟙 _ := by
      rw [Category.assoc, C.fac]
      exact relativePolynomialZeroIso_over A
    exact (higherShriekConstSourceIso ℓ e C.j C.p 0).symm ≪≫
      relativeAffineTopPoint ℓ _ C.p h
  | succ d ih =>
    let B := MvPolynomial (Fin d) A
    let D := relativePolynomialModel K A d
    let e := relativePolynomialSuccIso A d
    have h : (e.hom ≫ C.j) ≫ C.p = ((P1.ιU B ≫ P1.π B) ≫ D.j) ≫ D.p := by
      rw [Category.assoc, C.fac, Category.assoc, Category.assoc, D.fac]
      exact relativePolynomialSuccIso_over A d
    letI : SmoothOfRelativeDimension d (D.j ≫ D.p) :=
      D.fac.symm ▸ relativePolynomial_smooth A d
    exact (higherShriekConstSourceIso ℓ e C.j C.p (2 * (d + 1))).symm ≪≫
      relativeAffineTopStep ℓ hℓ A B (e.hom ≫ C.j) C.p D.j D.p hC
        (relativePolynomialModel_locallyProjective K A d) h d ≪≫
      ih D (relativePolynomialModel_locallyProjective K A d)

end WeilConjectures.PoincareDuality.TraceFK


