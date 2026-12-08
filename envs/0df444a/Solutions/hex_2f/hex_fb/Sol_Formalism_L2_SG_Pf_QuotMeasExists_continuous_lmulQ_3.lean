-- Prove2me | solution 3 for Formalism.L2.SG.Pf.QuotMeasExists.continuous_lmulQ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:30:57.43079+00:00
-- url     : https://prove2.me/submissions/345991a1-aa67-44b2-b97b-b9670578fe10

import Mathlib
import Definitions.hex_01.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_WeilIndicatorMeasures_MeasurableUnitMulIndicator
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_0f.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotMeasExists
import Theorems.hex_18.hex_0d.Thm_PI_QuotSetU_UnitaryGroupMassFormula_ModW_continuous_lmulQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open scoped ENNReal
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.QuotMeasExists
variable {m : ℕ}
variable {G S : Set (Matrix (Fin m) (Fin m) ℂ)}
theorem solution (a : Matrix (Fin m) (Fin m) ℂ) : Continuous (PI.lmulQ (m := m) a) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
