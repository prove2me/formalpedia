-- Prove2me | solution 1 for GlobalTheory.CellDens.vol_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:23:26.819963+00:00
-- url     : https://prove2.me/submissions/1708d5a4-97b9-4823-85c5-6379d96ea023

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
import Theorems.hex_81.hex_7f.Thm_GlobalTheory_T_volume_image_of_sqrt_two_isometric_linearEquiv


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
theorem _root_.solution (ρ : ℝ) : volume (dE k r '' Metric.ball (0 : EE k r) ρ) =
    2 ^ r * (volume (Metric.ball (0 : lieE (Nset k r)) ρ) * volume (Metric.ball (0 : lieE (Nset k r)) ρ) *
      (volume (Metric.ball (0 : Fin r → ℂ) ρ) * volume (Metric.ball (0 : lieE (Formalism.FourierDecayAlt.B2.UWb k r)) ρ))) := by
  rw [GlobalTheory.T.volume_image_of_sqrt_two_isometric_linearEquiv _ _ _ r (dE k r) norm_dL _ Metric.isOpen_ball.measurableSet, ← Prod.mk_zero_zero,
    ← ball_prod_same, ← Prod.mk_zero_zero, ← ball_prod_same, ← Prod.mk_zero_zero, ← ball_prod_same,
    Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
    Measure.prod_prod]
end GlobalTheory.CellDens
