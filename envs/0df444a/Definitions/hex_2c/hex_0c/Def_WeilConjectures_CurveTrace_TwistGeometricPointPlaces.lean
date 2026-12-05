-- Prove2me | Definitions.hex_2c.hex_0c.Def_WeilConjectures_CurveTrace_TwistGeometricPointPlaces
-- name    : WeilConjectures_CurveTrace_TwistGeometricPointPlaces
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:29:34.609327+00:00
-- url     : https://prove2.me/theorems/2c0c52dc-4402-5267-860a-1dd1cf975ffd
-- title:
--   Semilinear maps of curves on points and places
-- statement:
--   For an isomorphism $\theta:Y'\to Y$ of smooth proper integral curves over algebraically closed fields, semilinear for $\rho:K\cong K'$: `semilinearCurvePointMap`: the induced map on rational points, $l\mapsto\rho^{*}\circ l\circ\theta$, compatible with the place correspondence.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_16.hex_eb.Def_WeilConjectures_CurveTrace_PerfectFinitePointPermutation
import Definitions.hex_33.hex_39.Def_WeilConjectures_Etale_PicTransport

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Semilinear maps of curves on points and places -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Twist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsIntegral Y'] (θ : Y' ⟶ Y) [IsIso θ]
  {K K' : Type} [Field K] [Field K'] [IsAlgClosed K] [IsAlgClosed K']
  (c : Y ⟶ Spec (.of K)) (c' : Y' ⟶ Spec (.of K'))
  [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 c'] [IsProper c] [IsProper c']
  (ρ : K ≃+* K') (hθc : θ ≫ c = c' ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom))

/-- The map on rational points induced by a semilinear isomorphism of curves. -/
def semilinearCurvePointMap (l : (etalePt (kPts c')).obj (termObj Y')) :
    (etalePt (kPts c)).obj (termObj Y) :=
  ptMap θ c c' ρ hθc (termObj Y) ((etalePt (kPts c')).map (termU θ) l)

theorem semilinearCurvePointMap_val (l : (etalePt (kPts c')).obj (termObj Y')) :
    (semilinearCurvePointMap θ c c' ρ hθc l).1 = eK ρ ≫ l.1 ≫ θ :=
  ptMap_termU θ c c' ρ hθc l

include hθc in
theorem placeEquiv_semilinearCurvePointMap (l : (etalePt (kPts c')).obj (termObj Y')) :
    letI := ffAlg c
    letI := ffAlg c'
    Curve.placeEquivT ρ (psiFF θ) (psiFF_base θ c c' ρ hθc)
      (placeEquiv c (semilinearCurvePointMap θ c c' ρ hθc l)) = placeEquiv c' l := by
  letI := ffAlg c
  letI := ffAlg c'
  have hz : (semilinearCurvePointMap θ c c' ρ hθc l).1 (default : Spec (.of K)) =
      θ (l.1 (default : Spec (.of K'))) := by
    rw [semilinearCurvePointMap_val]
    change θ (l.1 (eK ρ (default : Spec (.of K)))) = θ (l.1 default)
    congr 2
    exact Subsingleton.elim _ _
  exact transport_place_of_stalk θ c c' ρ hθc _ _ hz _
    (placeOf_spec c (semilinearCurvePointMap θ c c' ρ hθc l)) _ (placeOf_spec c' l)

end WeilConjectures.CurveTrace.Twist


