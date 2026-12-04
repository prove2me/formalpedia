-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SatGramActL.left_action_of_local_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:56:26.985629+00:00
-- url     : https://prove2.me/submissions/53d7afc4-7e3d-48c4-8a22-4346e2a26d29

import Mathlib
import Definitions.hex_8e.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
import Definitions.hex_ca.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLIota
import Definitions.hex_ed.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLChi
import Definitions.hex_01.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLFinal
import Theorems.hex_3d.hex_0a.Thm_Formalism_L2_SG_Pf_SatGramActL_betaLift_holds
import Theorems.hex_1f.hex_f7.Thm_Formalism_L2_SG_Pf_SatGramActL_chiNLeft_holds
import Theorems.hex_52.hex_28.Thm_Formalism_L2_SG_Pf_SatGramActL_fundConj_holds
import Theorems.hex_8b.hex_7b.Thm_Formalism_L2_SG_Pf_SatGramActL_iotaLeft_holds
import Theorems.hex_ea.hex_eb.Thm_Formalism_L2_SG_Pf_SatGramActL_left_action_three_families
import Theorems.hex_6c.hex_1d.Thm_Formalism_L2_SG_Pf_SatGramActL_ooLeft_holds
import Theorems.hex_d2.hex_7e.Thm_Formalism_L2_SG_Pf_SatGramActL_sMemLeft_holds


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SatGramActL
namespace Formalism.L2.SG.Pf.SatGramActL
theorem _root_.solution (hPD : ∀ D : D7, Formalism.L2.SG.Saturated.PDIso D)
    (hGen : ∀ D : D7, Formalism.L2.SG.Saturated.GenIso (VS D) D.R.rS (gS D))
    (hIR : Formalism.L2.SG.Pf.SatGramRep.IotaRepC) (hAR : Formalism.L2.SG.Pf.SatGramRep.AmpRepNC) (hCB : ChiNBiAll) :
    LeftActC' :=
  left_action_three_families hPD betaLift_holds (sMemLeft_holds hGen hPD) iotaLeft_holds (chiNLeft_holds hCB) ooLeft_holds
    fundConj_holds hIR hAR
end Formalism.L2.SG.Pf.SatGramActL
