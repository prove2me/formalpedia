-- Prove2me | solution 1 for Formalism.MainNotions.closed_eventually_levelPrimeCoprimeStabiliser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:17:49.548146+00:00
-- url     : https://prove2.me/submissions/f8abab5b-ab13-4e38-887a-56551085d56d

import Definitions.hex_a7.hex_74.Def_Formalism_SharpRestriction_SmoothDesignExistence_FamilyLevelPrimeInputsOfSizes
import Definitions.hex_7a.hex_57.Def_Formalism_SharpRestriction_SmoothDesignExistence_DesignExistsDes
import Definitions.hex_71.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_PlugDgt
import Theorems.hex_75.hex_ac.Thm_Formalism_MainNotions_eventually_level_prime_coprime_stabiliser_of_design

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.Pk
namespace Formalism.MainNotions
theorem _root_.solution (𝒞 : FamClass) (C0 : ℝ) :
    Closed (Des 𝒞 C0) fun Fm _ => ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (_ : Fm.x1 < x) (i : Fm.Ix x), WeightDegreeSizes.LevelPrimeCoprimeStabiliser (Fm.D x i) := by
  refine ⟨1, one_pos, fun eps _ _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩, ?_⟩⟩
  intro Fm CH hc _
  exact eventually_level_prime_coprime_stabiliser_of_design hc
end Formalism.MainNotions
