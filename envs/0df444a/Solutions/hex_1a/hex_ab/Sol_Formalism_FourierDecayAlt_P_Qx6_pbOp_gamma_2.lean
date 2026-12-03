-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Qx6.pbOp_gamma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:50:27.550149+00:00
-- url     : https://prove2.me/submissions/e3a0335a-955e-48d3-997c-029b8329de7e

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_37.hex_b2.Thm_Formalism_FourierDecayAlt_P_Qx6_pbOp_smul
import Theorems.hex_bd.hex_e2.Thm_Formalism_FourierDecayAlt_P_Qx6_pbOp_const
import Theorems.hex_c3.hex_d6.Thm_Formalism_FourierDecayAlt_P_Qx6_diff_gamma
import Theorems.hex_f5.hex_1f.Thm_Formalism_FourierDecayAlt_P_Qx6_pbOp_nu
import Theorems.hex_0a.hex_20.Thm_Formalism_FourierDecayAlt_P_Qx6_gamma_succ
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (l : Fin r) {c : Fin r → ℂ} (hc : c ∈ OmX r) : ∀ n : ℕ,
    pbOp l (fun x : Fin r → ℂ => ((‖x l‖ ^ n : ℝ) : ℂ)) c = ((n : ℂ) / 2) * ((‖c l‖ ^ n : ℝ) : ℂ)
  | 0 => by simpa using pbOp_const l 1 c
  | n + 1 => by
    rw [gamma_succ, pbOp_smul l hc (diff_gamma l n hc) (diff_gamma l 1 hc), pbOp_nu l hc, solution l hc n]
    simp only [smul_eq_mul]
    push_cast
    ring
end Formalism.FourierDecayAlt.P.Qx6
