-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_foldr_diffStep_eventuallyEq_721e987a0e28
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:38:55.88596+00:00
-- url     : https://prove2.me/submissions/d5d873fc-f0ed-44f5-bf3f-2c8a70871135

import Mathlib
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_a9.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntNumOffBlocks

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
open MvPolynomial Filter GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
variable {K : Type*} [DecidableEq K] {ι : K → Type*}
variable [Fintype K] [∀ k, Fintype (ι k)]
omit [DecidableEq K] [Fintype K] [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution {h₁ h₂ : (K → ℤ) → ℤ} (h : h₁ =ᶠ[atTop] h₂) (l : List (K → ℤ)) :
    l.foldr diffStep h₁ =ᶠ[atTop] l.foldr diffStep h₂ := by
  induction l with
  | nil => exact h
  | cons b l ih =>
    have ht : Tendsto (fun m : K → ℤ => m - b) atTop atTop := by
      exact (tendsto_atTop_add_const_right atTop (-b) tendsto_id).congr fun m => by simp [sub_eq_add_neg]
    filter_upwards [ih, ht.eventually ih] with m hm hmb
    simp only [List.foldr_cons, diffStep, hm, hmb]
end GroundTheory.Heights₂.Heights.HilbertSamuel
