-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.dZb_wn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:12:06.91831+00:00
-- url     : https://prove2.me/submissions/b5ac3e04-d8ff-4657-bb37-4be7b665d458

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_4a.hex_86.Thm_Formalism_FourierDecayAlt_P_NFx4_dZ_congr
import Theorems.hex_62.hex_cf.Thm_Formalism_FourierDecayAlt_P_NFx4_dZ_dZb_comm
import Theorems.hex_43.hex_c9.Thm_Formalism_FourierDecayAlt_P_NFx4_contDiffOn_wn
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {U : Set ℂ}
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution (hU : IsOpen U) {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) (j l : ℕ) :
    Set.EqOn (dZb (wn j l f)) (wn j (l + 1) f) U := by
  induction j with
  | zero =>
    intro w _
    simp only [wn, Function.iterate_zero, id_eq, Function.iterate_succ_apply']
  | succ j ih =>
    intro w hw
    have e1 : wn (j + 1) l f = dZ (wn j l f) := by
      simp only [wn, Function.iterate_succ_apply']
    have e2 : wn (j + 1) (l + 1) f = dZ (wn j (l + 1) f) := by
      simp only [wn, Function.iterate_succ_apply']
    rw [e1, e2, ← dZ_dZb_comm hU (contDiffOn_wn hU hf j l) hw]
    exact dZ_congr hU ih hw
end Formalism.FourierDecayAlt.P.NFx4
