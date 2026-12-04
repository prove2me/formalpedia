-- Prove2me | solution 1 for GroundTheory.Global.isogCoeff_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:19:55.980674+00:00
-- url     : https://prove2.me/submissions/8a2e5a2f-0511-45c8-b6e0-5c808f46dc2f

import Mathlib
import Definitions.hex_ad.hex_cb.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionDegree
import Definitions.hex_ae.hex_5c.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstantField
import Definitions.hex_44.hex_35.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionDifferential
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_2f.hex_42.Thm_GroundTheory_Global_isogenyPullback_invariantDifferential
import Theorems.hex_af.hex_b9.Thm_GroundTheory_Global_isogenyPullback_invariantDifferential_eq_smul
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian KaehlerDifferential
open scoped Polynomial.Bivariate
universe u
variable {F : Type u} [Field F] (E : WeierstrassCurve F) [E.IsElliptic]
variable {E} {E' : WeierstrassCurve F} [E'.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (φ : Isogeny E E') {x y : E.toAffine.FunctionField}
    {h : (E'.baseChange E.toAffine.FunctionField).toAffine.Nonsingular x y}
    (hφ : φ.1 = Point.some x y h) :
    isogCoeff φ * (2 * y + algebraMap F _ E'.a₁ * x + algebraMap F _ E'.a₃) = invDeriv E x := by
  have e := (omegaAt_some_spec E' h).1
  rw [← hφ, ← isogenyPullback_invariantDifferential, isogenyPullback_invariantDifferential_eq_smul,
    smul_smul] at e
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃] at e
  rw [invDeriv, invCoeff_eq E e]
  ring
end GroundTheory.Global
