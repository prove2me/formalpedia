-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.pOp_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:29:46.129571+00:00
-- url     : https://prove2.me/submissions/a3fe2c7e-6f16-47e3-b910-531f37deb044

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_c4.hex_23.Thm_Formalism_QuantumDeterminants_WirtingerDerivatives_Wc_smul
import Theorems.hex_67.hex_c1.Thm_Formalism_QuantumDeterminants_WirtingerDerivatives_wirt_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (l : Fin r) {a : (Fin r → ℂ) → ℂ} {f : (Fin r → ℂ) → E} {c : Fin r → ℂ} (hc : c ∈ OmX r)
    (ha : DifferentiableAt ℝ a c) (hf : DifferentiableAt ℝ f c) :
    pOp l (fun x => a x • f x) c = a c • pOp l f c + pOp l a c • f c := by
  unfold pOp
  rw [if_pos hc, if_pos hc, if_pos hc, WirtingerDerivatives.wirt_eq, WirtingerDerivatives.wirt_eq, WirtingerDerivatives.wirt_eq,
    WirtingerDerivatives.Wc_smul ha hf, smul_add, smul_smul, smul_smul, smul_smul, smul_eq_mul, mul_comm (c l) (a c), add_comm]
end Formalism.FourierDecayAlt.P.Qx6
