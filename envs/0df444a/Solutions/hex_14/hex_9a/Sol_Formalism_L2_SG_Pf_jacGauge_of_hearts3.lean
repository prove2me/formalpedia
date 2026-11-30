-- Prove2me | solution 1 for Formalism.L2.SG.Pf.jacGauge_of_hearts3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:07:12.096952+00:00
-- url     : https://prove2.me/submissions/da5e6a2d-b529-4f22-ab70-50db43e87555

import Mathlib
import Definitions.hex_84.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstAll
import Definitions.hex_17.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolLim
import Definitions.hex_06.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_BruhatHaarOfSandwich
import Theorems.hex_58.hex_76.Thm_Formalism_L2_SG_Pf_BH_VL_volLim
import Theorems.hex_f7.hex_87.Thm_Formalism_L2_SG_Pf_jacGauge_of_sandwich_gaugeMeasure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.WB Formalism.L2.SG.Pf.GE
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hS : Sandwich) (hU : ExistsGaugeMeasureForEachRank) (hL : RhsWLim) : JacGauge :=
  jacGauge_of_sandwich_gaugeMeasure hS VL.volLim hU hL
end Formalism.L2.SG.Pf
