-- Prove2me | solution 1 for GlobalTheory.MellinDerivLinear.isMellinDeriv_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:10:41.090504+00:00
-- url     : https://prove2.me/submissions/6ca8046a-40a1-4db5-984f-4d5329ec81fd

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_56.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MellinDerivativeLinearComb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
open GlobalTheory GlobalTheory.MellinDerivLinear
namespace GlobalTheory.MellinDerivLinear
theorem _root_.solution {F G : ℝ → ℂ} {S T : ℂ} (hF : IsMellinDeriv F S)
    (hG : IsMellinDeriv G T) : IsMellinDeriv (fun u => F u + G u) (S + T) := by
  obtain ⟨C₁, C₀, hF0, hF1, rfl⟩ := hF
  obtain ⟨D₁, D₀, hG0, hG1, rfl⟩ := hG
  have e0 : (fun u : ℝ => (F u + G u - (C₁ + D₁) / u - (C₀ + D₀)) / u) =
      fun u => (F u - C₁ / u - C₀) / u + (G u - D₁ / u - D₀) / u := by
    funext u; ring
  have e1 : (fun u : ℝ => (F u + G u) / u) = fun u => F u / u + G u / u := by
    funext u; ring
  refine ⟨C₁ + D₁, C₀ + D₀, ?_, ?_, ?_⟩
  · rw [e0]; exact hF0.add hG0
  · rw [e1]; exact hF1.add hG1
  · rw [e0, e1, integral_add hF0 hG0, integral_add hF1 hG1]
    ring
end GlobalTheory.MellinDerivLinear
