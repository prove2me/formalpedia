-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionMixedIntegral_proof_d75042d5cae6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:42:42.91435+00:00
-- url     : https://prove2.me/submissions/7696dd7d-0c0c-485f-bd6f-9785fd21f4f2

import Mathlib
import Definitions.hex_af.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionMixedIntegral
import Definitions.hex_02.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionMixedBridge
import Definitions.hex_b8.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionInterpIntegral
import Definitions.hex_c5.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionMixedIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionMixedIntegral
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionMixedIntegral
theorem _root_.solution (hB : ResolutionMixedBridge.Statement) (hI : ResolutionInterpIntegral.Statement) :
    ResolutionMixedIntegral.Statement := by
  intro D Ω _ _ κ _ d m₁ hm₁
  rw [hI D Ω κ d m₁ hm₁]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hM : ∀ j : Fin D, IsSmoothMetric (if j.val < i then m₁ else d.m) := fun j => by
    split_ifs
    · exact hm₁
    · exact d.smooth
  have hpot : mixPot d.m m₁ D i = fun j z => Real.log ((if j.val < i then m₁ else d.m).ρ z) := by
    funext j z
    unfold mixPot
    split_ifs <;> rfl
  have hres : (fun j : Fin D => resPot d (if j.val < i then m₁ else d.m)) =
      fun j : Fin D => if j.val < i then resPot d m₁ else resPot d d.m := by
    funext j
    split_ifs <;> rfl
  rw [hpot, hB D Ω κ d (fun j => if j.val < i then m₁ else d.m) m₁ hM hm₁, hres]
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionMixedIntegral
