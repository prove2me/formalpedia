-- Prove2me | solution 1 for PositivityTheory.ThKF.polCount_of_derEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:45:43.09614+00:00
-- url     : https://prove2.me/submissions/3356d5ad-908a-481f-9912-2a3688417983

import Definitions.hex_f7.hex_7a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCount
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_bb.hex_2b.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCountFinal
import Theorems.hex_24.hex_6e.Thm_PositivityTheory_RL_fockEx
import Theorems.hex_aa.hex_72.Thm_PositivityTheory_RL_vacLine
import Theorems.hex_97.hex_b5.Thm_PositivityTheory_ThKF_PC_polCount_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.ThKF
namespace PositivityTheory.ThKF
theorem _root_.solution (h : GlobalTheory.RealLift.DerEx) : PolCount :=
  PC.polCount_of (PositivityTheory.RL.fockEx h) (PositivityTheory.RL.vacLine h)
end PositivityTheory.ThKF
