-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.iter_dZ_cmono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:04:12.65505+00:00
-- url     : https://prove2.me/submissions/bc73d47c-2e61-431d-aeed-764e6a25f238

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_27.hex_8f.Thm_Formalism_FourierDecayAlt_P_NFx4_dZ_cmono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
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
variable {U : Set ℂ}
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution (ζ0 c : ℂ) (j l a : ℕ) :
    dZ^[a] (fun x => c * mono ζ0 j l x) = fun w => (c * (j.descFactorial a : ℂ)) * mono ζ0 (j - a) l w := by
  induction a with
  | zero => funext w; simp
  | succ a ih =>
    rw [Function.iterate_succ_apply', ih, dZ_cmono]
    funext w
    rw [Nat.descFactorial_succ, Nat.sub_sub]
    push_cast
    ring
end Formalism.FourierDecayAlt.P.NFx4
