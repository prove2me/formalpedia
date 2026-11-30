-- Prove2me | solution 1 for Formalism.L2.S.Pv.PeriodG.measurableSet_sWN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T17:15:36.189616+00:00
-- url     : https://prove2.me/submissions/1d29e19c-7bc1-411c-81e9-7917a7b7c95d

import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
import Definitions.hex_d6.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurG
import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_bf.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_GrowthSphericalBound
import Definitions.hex_4f.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReproducingFormulaReduction
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_53.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PeriodG
import Theorems.hex_fe.hex_90.Thm_Formalism_FourierDecayAlt_P_B7_isClosed_UW
import Theorems.hex_b1.hex_ff.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_isClosed_UW
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_BridgeCSB_isClosed_N
import Theorems.hex_45.hex_74.Thm_Formalism_MainNotions_BridgeCSB_isClosed_UW
import Theorems.hex_e1.hex_77.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_isClosed_N
import Theorems.hex_2f.hex_9e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_isClosed_UW
import Theorems.hex_39.hex_fa.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_isClosed_N
import Theorems.hex_e0.hex_b0.Thm_PI_WUN_isClosed_N
import Theorems.hex_0a.hex_0e.Thm_PI_WUN_isClosed_UW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.PeriodG
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.BesselSplit
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [FiniteDimensional ℂ Vp]
namespace Formalism.L2.S.Pv.PeriodG
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) : MeasurableSet (sWN k r z) :=
  ((Formalism.MainNotions.BridgeCSB.isClosed_UW z).measurableSet.preimage measurable_fst).inter
    ((Formalism.MainNotions.BridgeCSB.isClosed_N).measurableSet.preimage measurable_snd)
end Formalism.L2.S.Pv.PeriodG
