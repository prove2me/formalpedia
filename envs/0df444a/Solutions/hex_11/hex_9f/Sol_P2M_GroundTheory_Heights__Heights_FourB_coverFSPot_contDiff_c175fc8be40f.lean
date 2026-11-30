-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_coverFSPot_contDiff_c175fc8be40f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:21:36.221057+00:00
-- url     : https://prove2.me/submissions/74ee99da-2caf-445f-9f50-9960ba422b5b

import Mathlib
import Definitions.hex_d7.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_Statements
import Definitions.hex_df.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsFSDensity
import Definitions.hex_57.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsChartPartition
import Definitions.hex_18.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsCoverInt
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_0e.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyCoverMass

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace GroundTheory.Heights₂.Heights.FourB
theorem _root_.solution (e : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (coverFSPot e) := by
  unfold coverFSPot
  refine contDiff_const.mul (ContDiff.log (contDiff_const.add
    (ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i))) fun z => ?_)
  positivity
end GroundTheory.Heights₂.Heights.FourB
