-- Prove2me | solution 1 for GlobalTheory.WeierstrassCurve.isRegularFn_ratio_one_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:12:06.295166+00:00
-- url     : https://prove2.me/submissions/cbfd8871-375d-4db2-994b-510b9c362277

import Mathlib
import Definitions.hex_c4.hex_b2.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjDehomA
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_bf.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_AwayToSectionFromZero
import Definitions.hex_10.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsRegularFnIffOfIsAffineOpen
import Definitions.hex_b9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsAffineHomOfIsPullbackSpecMap
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_54.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_SpecMapAwayFnEquivAwayChart
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_da.hex_24.Thm_GlobalTheory_WeierstrassCurve_originW_mem_nonZeroDivisors
import Theorems.hex_4d.hex_7d.Thm_GlobalTheory_Cartier_isRegularFn_iff_of_isAffineOpen
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_99.hex_ba.Thm_GlobalTheory_WeierstrassCurve_isAffineOpen_coordOpen
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ


attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap resG constFn)
open GlobalTheory.ProjFrac GlobalTheory.QCoh.Qcqs GlobalTheory.TangentOrigin
open GlobalTheory
open GlobalTheory.WeierstrassCurve
variable {R : Type} [CommRing R] (W : WeierstrassCurve R)
namespace GlobalTheory.WeierstrassCurve
theorem _root_.solution : Cartier.IsRegularFn (ratio W 1 2) := by
  rw [Cartier.isRegularFn_iff_of_isAffineOpen (isAffineOpen_coordOpen W 1)]
  refine mem_nonZeroDivisors_iff_left.2 fun a ha => ?_
  obtain ⟨a, rfl⟩ := (originFnEquiv W).surjective a
  have : originW W * a = 0 := (originFnEquiv W).injective (by
    rw [map_mul, originFnEquiv_originW, neg_mul, ha, neg_zero, map_zero])
  rw [mem_nonZeroDivisors_iff_left.1 (originW_mem_nonZeroDivisors W) a this, map_zero]
end GlobalTheory.WeierstrassCurve
