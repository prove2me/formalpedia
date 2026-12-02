-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.Pb_mulB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:14:27.758815+00:00
-- url     : https://prove2.me/submissions/b83f2c59-4409-4384-b801-f390cbe49784

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_e6.hex_55.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_congr
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_30.hex_9a.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_diff
import Theorems.hex_d6.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_good_crd
import Theorems.hex_cd.hex_72.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_good_mul
import Theorems.hex_37.hex_b2.Thm_Formalism_FourierDecayAlt_P_Qx6_pbOp_smul
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_3e.hex_ef.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_opL
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_cd.hex_6a.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_add
import Theorems.hex_59.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_comp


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
theorem _root_.solution (ho : IsOpen (UU Dc)) (l : Fin r) {a : Fn k r ℂ} (ha : SmoothFam k r L (UU Dc) a) :
    opB E L ho l 3 * mulB E L ho a = mulB E L ho a * opB E L ho l 3 + mulB E L ho (crd (opL l 3) a) := by
  have ha' : SmoothFam k r L (UU Dc) (crd (opL l 3) a) := Qx3.sf_opL (fun _ hx => hx.1) l 3 ha
  have g1 := sf_good_crd (E := E) (L := L) ho l 3
  have g2 := sf_good_mul (E := E) ho ha
  have g3 := sf_good_mul (E := E) ho ha'
  unfold opB mulB
  rw [← HatData.hat_comp g1 g2, ← HatData.hat_comp g2 g1, ← HatData.hat_add (g2.comp g1) g3]
  refine HatData.hat_congr (g1.comp g2) ((g2.comp g1).add g3) (fun Φ hΦ => (cutP_eq_iff _ _).2
    (fun c hc g hg hgD => ?_))
  exact pbOp_smul l hc (sf_diff ha hc hg hgD) (sf_diff hΦ hc hg hgD)
end Formalism.FourierDecayAlt.P.Qx6
