-- Prove2me | solution 1 for GlobalTheory.T.integral_eq_setIntegral_tsum_of_fundamentalDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:35:01.617141+00:00
-- url     : https://prove2.me/submissions/59825e28-4345-4860-892d-5fff5001eee7

import Mathlib
import Definitions.hex_be.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldIntegralFundamentalDomain
import Mathlib
import Definitions.hex_cd.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldIntegralFundamentalDomainStatement
import Theorems.hex_54.hex_ae.Thm_GlobalTheory_unfold_integral_fundamentalDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (Γ : AddSubgroup G) [Countable Γ] (μ : Measure G), μ.IsAddLeftInvariant → ∀ 𝓕 : Set G, IsAddFundamentalDomain Γ 𝓕 μ → ∀ c g : G → ℂ, Integrable c μ → Continuous g → (∃ B : ℝ, ∀ w, ‖g w‖ ≤ B) → ∫ w, c w * g w ∂μ = ∫ w in 𝓕, ∑' γ : Γ, c ((γ : G) + w) * g ((γ : G) + w) ∂μ := by
  first | exact @GlobalTheory.unfold_integral_fundamentalDomain | exact GlobalTheory.unfold_integral_fundamentalDomain | (intros; apply GlobalTheory.unfold_integral_fundamentalDomain <;> assumption)
end _root_.GlobalTheory.T
