-- Prove2me | solution 1 for GlobalTheory.PointUnif.IsExp.comp_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:39:44.137455+00:00
-- url     : https://prove2.me/submissions/49f40b5e-ad37-4195-b329-ab97a6d1ccff

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_cf.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueTangentLift
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_ff.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_IsLocallyConstantRankAtStalkEigenSub
import Definitions.hex_ba.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TateIsoExistsLiftOfTwoData
import Definitions.hex_5e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EpsPtScaleZero
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_30.hex_e1.Thm_GlobalTheory_PointUnif_deriv_linear
import Theorems.hex_96.hex_08.Thm_GlobalTheory_PointUnif_isHolTo_linear
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PointUnif
open GlobalTheory.TangentOrigin GlobalTheory.LieEtale GlobalTheory.EigenSplit
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {y : Sp ℂ ⟶ S} {g g' : ℕ}
variable {e : (Fin g → ℂ) → (Over.mk y ⟶ G)}
namespace GlobalTheory.PointUnif
namespace IsExp
theorem _root_.solution (he : IsExp e) (h : (Fin g' → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) : IsExp fun z => e (h z) := by
  have hd : ∀ w v, IsDerivAt0 (fun z => (e (h z)).left) w v ↔ IsDerivAt0 (fun z => (e z).left) (h w) v :=
    fun w v => deriv_linear he.2.2.1 h.toLinearMap
  refine ⟨fun z w => by simp only [map_add, he.1 _ _], he.2.1.comp h.surjective, isHolTo_linear he.2.2.1 h.toLinearMap,
    fun w => ?_, fun v hv => ?_⟩
  · simp only [hd]
    exact he.2.2.2.1 (h w)
  · simp only [hd]
    simp only [map_zero] at hv
    exact (h.toEquiv.existsUnique_congr_left (p := fun w => IsDerivAt0 (fun z => (e z).left) (h w) v.left)).2
      (by simpa using he.2.2.2.2 v hv)
end IsExp
end GlobalTheory.PointUnif
