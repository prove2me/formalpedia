-- Prove2me | solution 1 for GlobalTheory.MellinDerivLinear.isMellinDeriv_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:10:47.500649+00:00
-- url     : https://prove2.me/submissions/4c9c2e3a-2dcd-4185-a3d9-f7e82825f563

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
theorem _root_.solution {F : ℝ → ℂ} {T : ℂ} (c : ℂ) (hF : IsMellinDeriv F T) :
    IsMellinDeriv (fun u => c * F u) (c * T) := by
  obtain ⟨C₁, C₀, hF0, hF1, rfl⟩ := hF
  have e0 : (fun u : ℝ => (c * F u - c * C₁ / u - c * C₀) / u) =
      fun u => c * ((F u - C₁ / u - C₀) / u) := by
    funext u; ring
  have e1 : (fun u : ℝ => c * F u / u) = fun u => c * (F u / u) := by
    funext u; ring
  refine ⟨c * C₁, c * C₀, ?_, ?_, ?_⟩
  · rw [e0]; exact hF0.const_mul c
  · rw [e1]; exact hF1.const_mul c
  · rw [e0, e1, integral_const_mul, integral_const_mul]
    ring
end GlobalTheory.MellinDerivLinear
