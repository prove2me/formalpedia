-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms.radP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:13:32.262553+00:00
-- url     : https://prove2.me/submissions/e08db3b6-1ef3-47f1-9497-971de27135c7

import Definitions.hex_85.hex_0d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatProd
import Definitions.hex_d3.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatOpRFinal
import Definitions.hex_d9.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatBdd
import Definitions.hex_dd.hex_3b.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_HatCap
import Theorems.hex_b1.hex_ab.Thm_Formalism_FourierDecayAlt_P_CutMP_jDRRadP_of_steps
import Theorems.hex_e9.hex_7c.Thm_Formalism_FourierDecayAlt_P_CutMP_residue_first_move_holds
import Theorems.hex_27.hex_56.Thm_Formalism_FourierDecayAlt_P_CutMP_residue_second_move_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSectionVars false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
open Formalism.FourierDecayAlt.P.CutMP
namespace Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
theorem _root_.solution : JDRRadP := jDRRadP_of_steps residue_first_move_holds residue_second_move_holds
end Formalism.FourierDecayAlt.P.CutBP.LimitNormalForms
