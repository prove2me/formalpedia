-- Prove2me | Definitions.hex_eb.hex_c2.Def_WeilConjectures_CurveTrace_TwistCurvePointPermutation
-- name    : WeilConjectures_CurveTrace_TwistCurvePointPermutation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:31:59.501464+00:00
-- url     : https://prove2.me/theorems/ebc28edf-274e-5d1f-ba4c-e89bad8bb128
-- title:
--   Points of a curve as places
-- statement:
--   For a smooth proper integral curve $c:Y\to\operatorname{Spec}K$ over an algebraically closed field: `curvePointFibEquiv`: $K$-points as sections; `curveSemilinearBaseIso ρ`: the automorphism of $\operatorname{Spec}K$ induced by $\rho\in\operatorname{Aut}K$; `curvePointPlaceEquiv`: $K$-points are the places of the function field; a semilinear automorphism permutes both compatibly.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2c.hex_0c.Def_WeilConjectures_CurveTrace_TwistGeometricPointPlaces

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Points of a curve as places -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Twist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K] {Y : Scheme.{0}} [IsIntegral Y]
  (c : Y ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [IsProper c]

/-- Rational points of a curve as sections of the structure map. -/
def curvePointFibEquiv : (etalePt (kPts c)).obj (termObj Y) ≃ FibPt c (𝟙 (Spec (.of K))) where
  toFun l := ⟨l.val, (toSection c l).property⟩
  invFun l := ⟨l.val, by
    change (l.val ≫ 𝟙 Y) ≫ c = 𝟙 _
    simpa only [Category.comp_id] using l.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The automorphism of the spectrum induced by a field automorphism. -/
def curveSemilinearBaseIso (ρ : K ≃+* K) : Aut (Spec (.of K)) where
  hom := Spec.map (CommRingCat.ofHom ρ.toRingHom)
  inv := eK ρ
  hom_inv_id := comp_eK ρ
  inv_hom_id := eK_comp ρ

variable (θ : Aut Y) (ρ : K ≃+* K)
  (hθc : θ.hom ≫ c = c ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom))

theorem curvePointFibEquiv_permutation (l : (etalePt (kPts c)).obj (termObj Y)) :
    curvePointFibEquiv c (semilinearCurvePointMap θ.hom c c ρ hθc l) =
      finitePointPermutation c θ (curveSemilinearBaseIso ρ) hθc (curvePointFibEquiv c l) := by
  apply Subtype.ext
  change (semilinearCurvePointMap θ.hom c c ρ hθc l).val = _
  rw [semilinearCurvePointMap_val]
  rfl

/-- Rational points of a curve as places of its function field. -/
def curvePointPlaceEquiv : FibPt c (𝟙 (Spec (.of K))) ≃ @AlgebraicCurve.Place K Y.functionField _ _ (ffAlg c) :=
  (curvePointFibEquiv c).symm.trans (placeEquiv c)

include hθc in
theorem curvePointPlaceEquiv_permutation (x : FibPt c (𝟙 (Spec (.of K)))) :
    letI := ffAlg c
    Curve.placeEquivT ρ (psiFF θ.hom) (psiFF_base θ.hom c c ρ hθc)
      (curvePointPlaceEquiv c
        (finitePointPermutation c θ (curveSemilinearBaseIso ρ) hθc x)) =
      curvePointPlaceEquiv c x := by
  letI := ffAlg c
  have hl : (curvePointFibEquiv c).symm
      (finitePointPermutation c θ (curveSemilinearBaseIso ρ) hθc x) =
      semilinearCurvePointMap θ.hom c c ρ hθc ((curvePointFibEquiv c).symm x) := by
    apply (curvePointFibEquiv c).injective
    rw [Equiv.apply_symm_apply, curvePointFibEquiv_permutation, Equiv.apply_symm_apply]
  change Curve.placeEquivT ρ (psiFF θ.hom) (psiFF_base θ.hom c c ρ hθc)
    (placeEquiv c ((curvePointFibEquiv c).symm
      (finitePointPermutation c θ (curveSemilinearBaseIso ρ) hθc x))) = _
  rw [hl]
  exact placeEquiv_semilinearCurvePointMap θ.hom c c ρ hθc ((curvePointFibEquiv c).symm x)

end WeilConjectures.CurveTrace.Twist


