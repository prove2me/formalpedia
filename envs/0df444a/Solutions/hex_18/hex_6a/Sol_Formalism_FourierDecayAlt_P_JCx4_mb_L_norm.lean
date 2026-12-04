-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx4.mb_L_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:48:06.633796+00:00
-- url     : https://prove2.me/submissions/94b14a3e-ca04-4362-ae26-7f2ea250e37e

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_f7.hex_a1.Thm_Formalism_FourierDecayAlt_P_JCx4_mb_L_apply
import Theorems.hex_19.hex_cd.Thm_Formalism_FourierDecayAlt_P_JCx4_mb_dirv_norm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx4
open Formalism.FourierDecayAlt.P.BetaSesquilinearity
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.JCx4
theorem _root_.solution (x : Bool × Mat k r) (hx : ‖x.2‖ ≤ 1) :
    ‖mb_L x‖ ≤ ((2 * r + k + 1 : ℕ) : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  rw [mb_L_apply, LinearIsometryEquiv.norm_map]
  have h1 := mb_dirv_norm x hx (mb_e k r v)
  rwa [LinearIsometryEquiv.norm_map] at h1
end Formalism.FourierDecayAlt.P.JCx4
