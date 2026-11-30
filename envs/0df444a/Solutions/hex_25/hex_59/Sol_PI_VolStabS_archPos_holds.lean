-- Prove2me | solution 1 for PI.VolStabS.archPos_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:13:01.511477+00:00
-- url     : https://prove2.me/submissions/de7d010c-7430-4436-a8d0-96df7fe8f4cf

import Mathlib
import Definitions.hex_10.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensPos
import Definitions.hex_a8.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LBSubm
import Definitions.hex_5b.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfAll
import Definitions.hex_61.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfSS
import Definitions.hex_db.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ArchPosHolds
import Theorems.hex_47.hex_81.Thm_PI_VolStabS_lbInf_holds
import Theorems.hex_c2.hex_cf.Thm_PI_VolStabS_archPos_of_lb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
  Filter Topology Set LocPosW
open scoped TensorProduct ENNReal
namespace PI.VolStabS
theorem _root_.solution : ArchPos := archPos_of_lb lbInf_holds
end PI.VolStabS
