-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FSInv_FormIntegral_proof_3d1e0087f289
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:42:42.979344+00:00
-- url     : https://prove2.me/submissions/d72bb51e-2e17-4b3c-b954-42f278e69bf0

import Mathlib
import Definitions.hex_f2.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_Statements
import Definitions.hex_a2.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PFormIntegral
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_5a.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_CP_fsVolumeDensity_pos_bae97233dfca
import Theorems.hex_7b.hex_91.Thm_P2M_GroundTheory_Heights__Heights_CP_measurable_fsVolumeDensity_3dd24d3b5616
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ComplexConjugate Matrix ENNReal
open MeasureTheory Set MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.FSInv
open CP
namespace GroundTheory.Heights₂.Heights.FSInv
namespace FormIntegral
theorem _root_.solution (hC : ChartIndep.Statement) : FormIntegral.Statement := by
  intro N i g hg
  rw [hC N i] at hg ⊢
  rw [integral_map (measurable_chartInv i).aemeasurable hg, fsChartMeasure]
  have hd : (fun z => ENNReal.ofReal (fsVolumeDensity (N := N) i z)) =
      fun z => (((fsVolumeDensity (N := N) i z).toNNReal : NNReal) : ℝ≥0∞) := rfl
  rw [hd, integral_withDensity_eq_integral_smul (measurable_fsVolumeDensity i).real_toNNReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (fsVolumeDensity_pos i z).le, smul_eq_mul]
  rw [fsVolumeDensity, mul_comm]
end FormIntegral
end GroundTheory.Heights₂.Heights.FSInv
