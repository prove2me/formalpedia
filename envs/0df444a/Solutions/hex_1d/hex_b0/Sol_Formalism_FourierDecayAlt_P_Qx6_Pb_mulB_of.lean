-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.Pb_mulB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:16:07.204271+00:00
-- url     : https://prove2.me/submissions/82b6a7c1-d37f-42eb-bcac-6809d0c0b218

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_8a.hex_6d.Thm_Formalism_FourierDecayAlt_P_Qx6_mulB_congr
import Theorems.hex_be.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_mulB_smul
import Theorems.hex_0a.hex_c3.Thm_Formalism_FourierDecayAlt_P_Qx6_Pb_mulB
import Theorems.hex_07.hex_de.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_csmul
import Theorems.hex_3e.hex_ef.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_opL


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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {L : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (ho : IsOpen (UU Dc)) (l : Fin r) {a : Fn k r ℂ} (ha : SmoothFam k r L (UU Dc) a) (s : ℂ)
    (h : ∀ c ∈ OmX r, ∀ g, pbOp l (fun c' => a c' g) c = s * a c g) :
    opB E L ho l 3 * mulB E L ho a = mulB E L ho a * (opB E L ho l 3 + s • 1) := by
  rw [Pb_mulB ho l ha, mulB_congr ho (Qx3.sf_opL (fun _ hx => hx.1) l 3 ha) (Qx3.sf_csmul s ha)
    (fun c hc g _ _ => h c hc g)]
  have : mulB E L ho (fun c g => s • a c g) = s • mulB E L ho a := mulB_smul ho ha s
  rw [this, mul_add, mul_smul_comm, mul_one]
end Formalism.FourierDecayAlt.P.Qx6
