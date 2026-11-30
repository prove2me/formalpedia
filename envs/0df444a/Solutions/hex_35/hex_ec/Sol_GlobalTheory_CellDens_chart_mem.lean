-- Prove2me | solution 1 for GlobalTheory.CellDens.chart_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:53:40.751174+00:00
-- url     : https://prove2.me/submissions/f96c14f8-ff0d-4535-9ab6-d6caaaea04ce

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChartStatement
import Definitions.hex_50.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraBesselModelMiddleUnitaryEntriesStatement
import Definitions.hex_ad.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieEntriesUnipotentBesselNCharacterizationStatement
import Definitions.hex_ef.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselBigCellCoordinatesUniqueStatement
import Definitions.hex_c9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExpInjectiveStrictUpperTriangularStatement
import Definitions.hex_0a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellChartDifferentialSkewAndFrobeniusStatement
import Definitions.hex_7f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellChartDifferentialSurjectiveSkewStatement
import Definitions.hex_d7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeImageOfSqrtTwoIsometricLinearEquivStatement
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellExponentialChartStrictDifferentiableSummaStatement
import Definitions.hex_52.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoBallMeanBigCellWeightStatement
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralBigCellHaarDensityConstant
import Theorems.hex_e7.hex_16.Thm_GlobalTheory_CellDens_exp_N
import Theorems.hex_30.hex_82.Thm_GlobalTheory_CellDens_exp_lieElementFrobeniusMatrix_mem_besselUWb
import Theorems.hex_ec.hex_1f.Thm_GlobalTheory_CellDens_bc_mem
import Theorems.hex_49.hex_76.Thm_GlobalTheory_CellDens_wC_mem
import Theorems.hex_bf.hex_de.Thm_GlobalTheory_CellDens_one_add_ne
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_6e.hex_4b.Thm_Formalism_FourierDecayAlt_P_unitary_group_closed
import Theorems.hex_4c.hex_e6.Thm_Formalism_UG_P_bc_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellDens
variable {k r : ℕ}
namespace GlobalTheory.CellDens
theorem _root_.solution {v : EE k r} (hv : v ∈ Metric.ball (0 : EE k r) 1) : chart k r v ∈ GG k r := by
  have hG := Formalism.FourierDecayAlt.P.unitary_group_closed k r
  have hx : ‖v.2.1‖ < 1 := lt_of_le_of_lt ((norm_fst_le _).trans (norm_snd_le _)) (mem_ball_zero_iff.1 hv)
  unfold chart
  rw [Matrix.exp_neg]
  exact hG.mul_mem _ wC_mem _ (hG.mul_mem _ (hG.mul_mem _ (hG.mul_mem _ (hG.inv_mem _ (exp_N _).1) _
    (bc_mem (one_add_ne hx))) _ (exp_lieElementFrobeniusMatrix_mem_besselUWb _).1) _ (exp_N _).1)
end GlobalTheory.CellDens
