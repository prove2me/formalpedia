-- Prove2me | solution 1 for P2M_Formalism_L2_SG_NormCut_normExpSatC__of_acts_5466801ec18c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:22:55.958573+00:00
-- url     : https://prove2.me/submissions/afe7ce74-a353-40fb-994d-b625b8a31890

import Mathlib
import Definitions.hex_95.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormClosed
import Definitions.hex_50.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLStmt
import Definitions.hex_5e.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActR
import Definitions.hex_44.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsLeviOntoSEnd
import Definitions.hex_ff.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramCPf
import Theorems.hex_a6.hex_e4.Thm_P2M_Formalism_L2_SG_NormCut_satGramC__of_161357ec4fbe
import Theorems.hex_b4.hex_7b.Thm_Formalism_L2_SG_NormCut_leviOntoC_holds
import Theorems.hex_19.hex_28.Thm_P2M_Formalism_L2_SG_NormCut_normExpSatC__of_87e93695365c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut
namespace Formalism.L2.SG.NormCut
theorem _root_.solution (hN : NeatC) (hM : MassAC) (hL : Formalism.L2.SG.Pf.SatGramActL.LeftActC')
    (hR : Formalism.L2.SG.Pf.SatGramActR.RightActC') : NormExpSatC' :=
  normExpSatC'_of hN leviOntoC_holds hM (satGramC'_of hL hR)
end Formalism.L2.SG.NormCut
