-- Prove2me | solution 1 for Formalism.L2.SG.Pf.jacGauge_of_sandwich_rhsWLim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:22:24.292585+00:00
-- url     : https://prove2.me/submissions/d62d1bc6-d9e1-4ce3-bd4f-2e61a5561bf8

import Mathlib
import Definitions.hex_06.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_BruhatHaarOfSandwich
import Definitions.hex_4b.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ExistsGaugeNormalizedStabilizer
import Definitions.hex_f4.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacGaugeOfSandwichRhsWLim
import Theorems.hex_ae.hex_46.Thm_Formalism_L2_SG_Pf_GE_existsGaugeNormalizedStabilizer
import Theorems.hex_14.hex_9a.Thm_Formalism_L2_SG_Pf_jacGauge_of_hearts3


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
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hS : BH.Sandwich) (hL : WB.RhsWLim) : JacGauge :=
  jacGauge_of_hearts3 hS GE.existsGaugeNormalizedStabilizer hL
end Formalism.L2.SG.Pf
