-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.fderiv_cmono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:40:06.155969+00:00
-- url     : https://prove2.me/submissions/1196a0ec-08ab-4dce-b713-35c37f01b475

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul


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
theorem _root_.solution (ζ0 c : ℂ) (j l : ℕ) (w v : ℂ) :
    fderiv ℝ (fun x => c * mono ζ0 j l x) w v =
      (c * j * mono ζ0 (j - 1) l w) * v + (c * l * mono ζ0 j (l - 1) w) * star v := by
  have hp : HasDerivAt (fun x : ℂ => (x - ζ0) ^ j) ((j : ℂ) * (w - ζ0) ^ (j - 1) * 1) w :=
    ((hasDerivAt_id w).sub_const ζ0).pow j
  have hpl : HasDerivAt (fun x : ℂ => (x - ζ0) ^ l) ((l : ℂ) * (w - ζ0) ^ (l - 1) * 1) w :=
    ((hasDerivAt_id w).sub_const ζ0).pow l
  have hp' := hp.hasFDerivAt.restrictScalars ℝ
  have hq' := (hpl.hasFDerivAt.restrictScalars ℝ).star
  have e : (fun x => c * mono ζ0 j l x) = fun x => c * ((x - ζ0) ^ j * star ((x - ζ0) ^ l)) := by
    funext x
    simp [mono, star_pow, star_sub]
  have H : HasFDerivAt (fun x => c * ((x - ζ0) ^ j * star ((x - ζ0) ^ l))) _ w := (hp'.mul hq').const_mul c
  rw [e, H.fderiv]
  simp [mono, star_pow, star_sub, star_mul', smul_eq_mul]
  ring
end Formalism.FourierDecayAlt.P.NFx4
