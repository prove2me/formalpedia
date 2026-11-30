-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.good_mB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:42:01.096666+00:00
-- url     : https://prove2.me/submissions/3b5a9063-6322-41ab-a208-0b85d2f1d5dc

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_dd.hex_eb.Thm_Formalism_FourierDecayAlt_P_Qx6_open_slice
import Theorems.hex_03.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_good_grp
import Theorems.hex_79.hex_f1.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_ll
import Theorems.hex_a4.hex_0b.Thm_Formalism_FourierDecayAlt_P_Qx2_good_qminor
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx3_pres_qminor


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
variable {L : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (ho : IsOpen (UU Dc)) {t : ℕ} (a b : Fin t → Fin (mdim k r L)) (u : ℂ) :
    (sfData E L ho).Good (grp (qminorOp (EH k r) (posL k r L ∘ a) (posL k r L ∘ b) u)) :=
  sf_good_grp ho (Qx3.pres_qminor a b u) (fun _ hc => (Qx2.good_qminor (open_slice ho hc) a b u).ll)
end Formalism.FourierDecayAlt.P.Qx6
