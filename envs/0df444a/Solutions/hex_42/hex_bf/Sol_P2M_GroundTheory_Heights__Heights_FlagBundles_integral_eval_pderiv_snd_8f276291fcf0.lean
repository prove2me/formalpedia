-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_integral_eval_pderiv_snd_8f276291fcf0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:44:38.372216+00:00
-- url     : https://prove2.me/submissions/6e08d814-0bb8-462c-9c9b-cb2ff18e7abd

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_61.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PGHatIdentity
import Theorems.hex_05.hex_db.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_hasDerivAt_eval_snd_7a14b63f2fd1
import Theorems.hex_64.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_continuous_eval_snd_53bb6ae06863

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution (P : MvPolynomial (Fin 2) ℝ) (s a b : ℝ) :
    ∫ u in a..b, eval ![s, u] (pderiv 1 P) = eval ![s, b] P - eval ![s, a] P :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_eval_snd P s u)
    ((continuous_eval_snd _ s).intervalIntegrable a b)
end GroundTheory.Heights₂.Heights.FlagBundles
