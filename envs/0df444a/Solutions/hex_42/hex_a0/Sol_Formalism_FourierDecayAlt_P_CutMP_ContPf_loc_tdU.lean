-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.ContPf.loc_tdU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:41:53.715653+00:00
-- url     : https://prove2.me/submissions/1e7c4eb9-fcd0-40a4-96ff-a739c08fecaf

import Definitions.hex_c5.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPCont
import Definitions.hex_ce.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResGContDiffAt
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_c9.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPContPf
import Theorems.hex_c2.hex_f4.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_loc_id
import Theorems.hex_9e.hex_8a.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_loc_zero
import Theorems.hex_58.hex_ee.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_loc_pOp
import Theorems.hex_3e.hex_05.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_loc_cOp
import Theorems.hex_f3.hex_32.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_loc_ciOp
import Theorems.hex_1e.hex_5d.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_loc_comp
import Theorems.hex_5e.hex_0d.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_loc_add
import Theorems.hex_b4.hex_e1.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_loc_sub
import Theorems.hex_e4.hex_8b.Thm_Formalism_FourierDecayAlt_P_CutMP_ContPf_loc_smul
import Theorems.hex_35.hex_9a.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_loc_zero
import Theorems.hex_cf.hex_b4.Thm_Formalism_FourierDecayAlt_P_LieDecompositionLocal_loc_add
import Theorems.hex_27.hex_25.Thm_Formalism_FourierDecayAlt_Q_EabGlW_loc_add
import Theorems.hex_3a.hex_5e.Thm_Formalism_FourierDecayAlt_Q_EabGlW_loc_sub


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
theorem _root_.solution (Y : ℂ) (b : Fin 2) : ∀ m, Loc (tdU (X := X) r Y m b)
  | 0 => by
    unfold tdU
    split_ifs
    · exact loc_id
    · exact loc_zero
  | 1 => by
    unfold tdU
    split_ifs
    · exact loc_add (loc_smul Y loc_id) (loc_pOp _)
    · exact loc_ciOp _
    · exact loc_zero
  | m + 2 => by
    have ih1 := solution Y b (m + 1)
    have ih0 := solution Y b m
    unfold tdU
    split_ifs
    · exact loc_sub (loc_add (loc_smul Y ih1) (loc_comp (loc_pOp _) ih1)) (loc_comp (loc_cOp _) (loc_comp (loc_ciOp _) ih0))
    · exact loc_zero
end Formalism.FourierDecayAlt.P.CutMP.ContPf
