-- Prove2me | solution 1 for PI.VolStabW.archPos_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:07:48.802471+00:00
-- url     : https://prove2.me/submissions/76b039ab-0f6f-4994-b368-6cca7eebe0f5

import Mathlib
import Definitions.hex_3e.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensPos
import Definitions.hex_f6.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LBSubm
import Definitions.hex_67.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_DensInfAll
import Definitions.hex_1e.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_DensInfSS
import Definitions.hex_c7.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_ArchPosHolds
import Theorems.hex_80.hex_f6.Thm_PI_VolStabW_lbInf_holds
import Theorems.hex_ea.hex_81.Thm_PI_VolStabW_archPos_of_lb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
  Filter Topology Set LocPosW
open scoped TensorProduct ENNReal
namespace PI.VolStabW
theorem _root_.solution : ArchPos := archPos_of_lb lbInf_holds
end PI.VolStabW
