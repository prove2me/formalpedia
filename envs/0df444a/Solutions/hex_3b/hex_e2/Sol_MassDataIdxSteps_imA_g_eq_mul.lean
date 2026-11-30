-- Prove2me | solution 1 for MassDataIdxSteps.imA_g_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:36:22.475482+00:00
-- url     : https://prove2.me/submissions/da48d0fe-f0f9-48a6-a1b0-ca75289b5f5f

import Definitions.hex_d4.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAGNonunit
import Definitions.hex_be.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAGOthNotDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting
variable {D : D7} (X : HidaSetting D)
namespace MassDataIdxSteps
theorem _root_.solution (p : TypX X) : X.B.g = gOf p * gOth X p := by
  rw [X.g_eq]; unfold gOf gOth; split_ifs
  · rfl
  · exact mul_comm _ _
end MassDataIdxSteps
