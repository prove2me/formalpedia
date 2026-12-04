-- Prove2me | solution 1 for Formalism.L2.SG.Pf.massAC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:10:01.880237+00:00
-- url     : https://prove2.me/submissions/57ae6832-6a60-43d8-a4f1-c3fbd7afa905

import Mathlib
import Definitions.hex_02.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActMass
import Definitions.hex_a3.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UnipotentInLevelSubgroup
import Definitions.hex_d5.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActMassC
import Theorems.hex_2d.hex_bc.Thm_Formalism_L2_SG_Closed_NeatC_holds
import Theorems.hex_7a.hex_1e.Thm_Formalism_L2_SG_Pf_massAC_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf
theorem _root_.solution : Formalism.L2.SG.NormCut.MassAC :=
  massAC_of Formalism.L2.SG.Closed.NeatC_holds
end Formalism.L2.SG.Pf
