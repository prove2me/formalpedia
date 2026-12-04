-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.ContPf.eS_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:07:07.976244+00:00
-- url     : https://prove2.me/submissions/6baa3d56-9055-499a-8371-4f96c4f89952

import Definitions.hex_c5.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPCont
import Definitions.hex_ce.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResGContDiffAt
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_c9.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPContPf
import Theorems.hex_a9.hex_df.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_opE_comm
import Theorems.hex_3d.hex_b2.Thm_Formalism_FourierDecayAlt_P_Qx8_opE_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.ContPf
variable {r : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
namespace Formalism.FourierDecayAlt.P.CutMP.ContPf
theorem _root_.solution (i j : ℕ) (hij : i ≠ j) (p q : Fin 6) : Commute (eS (r := r) X i p) (eS X j q) := by
  unfold eS
  split_ifs with hi hj hj
  · exact opE_comm _ _ (fun e => hij (congrArg Fin.val e)) p q
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _
end Formalism.FourierDecayAlt.P.CutMP.ContPf
