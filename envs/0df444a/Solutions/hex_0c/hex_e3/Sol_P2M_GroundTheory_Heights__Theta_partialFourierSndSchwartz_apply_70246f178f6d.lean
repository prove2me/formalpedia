-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_partialFourierSndSchwartz_apply_70246f178f6d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:42.633772+00:00
-- url     : https://prove2.me/submissions/b17d6436-b9e1-417c-9ae6-fb9543396fd6

import Mathlib
import Definitions.hex_7d.hex_75.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierSchwartz

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open MeasureTheory SchwartzMap Real Complex Filter Topology
open scoped FourierTransform ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {V₁ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] {ι : Type} [Fintype ι]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution (F : 𝓢(V₁ × (EuclideanSpace ℝ ι), E)) (x : V₁) (w : (EuclideanSpace ℝ ι)) :
    partialFourierSndSchwartz F (x, w) = ∫ v, 𝐞 (-inner ℝ v w) • F (x, v) :=
  partialFourierSnd_apply _ _ _
end GroundTheory.Heights₂.Theta
