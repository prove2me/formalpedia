-- Prove2me | solution 1 for Formalism.L2.SG.Pf.gaugeExists_of_sandwich_rhsWLim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:49:49.646814+00:00
-- url     : https://prove2.me/submissions/2d2d4910-2656-47ae-acb8-27bbd7ee88e6

import Mathlib
import Definitions.hex_ac.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstWbGlue
import Definitions.hex_84.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstAll
import Theorems.hex_12.hex_99.Thm_Formalism_L2_SG_Pf_BH_gaugeShift
import Theorems.hex_5e.hex_56.Thm_Formalism_L2_SG_Pf_BH_rhsLim_of
import Theorems.hex_dd.hex_13.Thm_Formalism_L2_SG_Pf_GE_gaugeExists_of
import Theorems.hex_52.hex_03.Thm_Formalism_L2_SG_Pf_GE_gaugeShiftW
import Theorems.hex_cc.hex_96.Thm_Formalism_L2_SG_Pf_GE_rhsHaar
import Theorems.hex_b1.hex_1d.Thm_Formalism_L2_SG_Pf_GE_rhsWHaar
import Theorems.hex_b0.hex_58.Thm_Formalism_L2_SG_Pf_GE_wbDataEx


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
theorem _root_.solution (hS : Sandwich) (hV : VolLim) (hU : ExistsGaugeMeasureForEachRank) (hL : RhsWLim) : GaugeExists :=
  gaugeExists_of rhsHaar rhsWHaar wbDataEx hU gaugeShift gaugeShiftW (rhsLim_of hS hV) hL
end Formalism.L2.SG.Pf
