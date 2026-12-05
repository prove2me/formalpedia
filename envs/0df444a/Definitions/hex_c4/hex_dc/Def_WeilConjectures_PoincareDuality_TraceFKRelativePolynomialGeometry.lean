-- Prove2me | Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry
-- name    : WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:35:27.763441+00:00
-- url     : https://prove2.me/theorems/c4dccad4-051c-57ad-bfc4-e83ae1c3c18c
-- title:
--   Relative affine spaces
-- statement:
--   $\mathbb A^d_A$ is smooth of dimension $d$; $\mathbb A^{d+1}_A\cong\mathbb A^1_{\mathbb A^d_A}$ and $\mathbb A^0_A\cong\operatorname{Spec}A$ over $A$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b2.hex_0d.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Relative affine spaces -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open WeilConjectures.ProjLine
namespace WeilConjectures.PoincareDuality.TraceFK

theorem relativePolynomial_smooth (A : Type) [CommRing A] (d : ℕ) :
    SmoothOfRelativeDimension d
      (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  have h := MvPolynomial.isStandardSmoothOfRelativeDimension_natCard A (Fin d)
  rw [Nat.card_fin] at h
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).mpr h

/-- `𝔸^{d+1}_A` is the affine line over `𝔸^d_A`. -/
def relativePolynomialSuccIso (A : Type) [CommRing A] (d : ℕ) :
    Spec (.of (Polynomial (MvPolynomial (Fin d) A))) ≅
      Spec (.of (MvPolynomial (Fin (d + 1)) A)) :=
  Scheme.Spec.mapIso ((MvPolynomial.finSuccEquiv A d).toRingEquiv.toCommRingCatIso).op

theorem relativePolynomialSuccIso_over (A : Type) [CommRing A] (d : ℕ) :
    (relativePolynomialSuccIso A d).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (d + 1)) A))) =
      (P1.ιU (MvPolynomial (Fin d) A) ≫ P1.π (MvPolynomial (Fin d) A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) := by
  rw [P1.ιU_π]
  change Spec.map (CommRingCat.ofHom (MvPolynomial.finSuccEquiv A d).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin (d + 1)) A))) = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun z ↦ (MvPolynomial.finSuccEquiv A d).commutes z)

/-- `𝔸⁰_A` is `Spec A`. -/
def relativePolynomialZeroIso (A : Type) [CommRing A] :
    Spec (.of A) ≅ Spec (.of (MvPolynomial (Fin 0) A)) :=
  Scheme.Spec.mapIso ((MvPolynomial.isEmptyRingEquiv A (Fin 0)).toCommRingCatIso).op

theorem relativePolynomialZeroIso_over (A : Type) [CommRing A] :
    (relativePolynomialZeroIso A).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 0) A))) = 𝟙 _ := by
  change Spec.map (CommRingCat.ofHom (MvPolynomial.isEmptyRingEquiv A (Fin 0)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 0) A))) = _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun z ↦ ?_)
  simp [MvPolynomial.algebraMap_eq, ← MvPolynomial.isEmptyRingEquiv_symm_apply]

end WeilConjectures.PoincareDuality.TraceFK


