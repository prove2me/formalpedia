-- Prove2me | solution 1 for GlobalTheory.differentiableOn_double_integral_of_bounded_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:49:50.995825+00:00
-- url     : https://prove2.me/submissions/ffe8748f-c6b1-4236-a78e-bed866849c2c

import Mathlib
import Definitions.hex_4b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicParamIntegral
import Theorems.hex_c7.hex_04.Thm_GlobalTheory_differentiableOn_integral_of_bounded_holomorphic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (θ : β → α → ℂ) (H : ℂ → α → ℂ) (s₀ : ℂ) (r M : ℝ),
    (∀ s ∈ Metric.ball s₀ r, AEStronglyMeasurable (fun p : β × α => θ p.1 p.2 * H s p.2) (ν.prod μ)) →
    (∀ a, DifferentiableOn ℂ (fun s => H s a) (Metric.ball s₀ r)) →
    (∀ s ∈ Metric.ball s₀ r, ∀ b a, ‖θ b a * H s a‖ ≤ M) →
    DifferentiableOn ℂ (fun s => ∫ b, ∫ a, θ b a * H s a ∂μ ∂ν) (Metric.ball s₀ r) := by
  intro α β _ _ μ ν _ _ θ H s₀ r M h1 h2 h3
  have hd := differentiableOn_integral_of_bounded_holomorphic (ν.prod μ)
    (fun s p => θ p.1 p.2 * H s p.2) s₀ r M h1 (fun p => (h2 p.2).const_mul _)
    (fun s hs p => h3 s hs p.1 p.2)
  refine hd.congr fun s hs => ?_
  exact (integral_prod _ (Integrable.of_bound (h1 s hs) M
    (ae_of_all _ fun p => h3 s hs p.1 p.2))).symm
end GlobalTheory
