-- Prove2me | solution 1 for GlobalTheory.SchwartzCharMul.exists_charMul_schwartz_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:38:49.858167+00:00
-- url     : https://prove2.me/submissions/88002fa7-4622-47c7-9ee2-b9060a75d772

import Mathlib
import Definitions.hex_47.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierModulatedSchwartzBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap ContDiff
open GlobalTheory GlobalTheory.SchwartzCharMul
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace GlobalTheory.SchwartzCharMul
theorem _root_.solution :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (g : SchwartzMap V ℂ),
    ∃ H : (V →L[ℝ] ℝ) → SchwartzMap V ℂ, (∀ ξ x, H ξ x = Complex.exp ((ξ x : ℂ) * Complex.I) * g x) ∧
      ∀ k n : ℕ, ∃ C : ℝ, ∀ ξ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (H ξ) x‖ ≤ C * (1 + ‖ξ‖) ^ n := by
  intro V _ _ _ g
  refine ⟨charMul g, fun ξ x => rfl, fun k n =>
    ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * SchwartzMap.seminorm ℂ k (n - i) g,
      fun ξ x => ?_⟩⟩
  exact norm_pow_mul_iteratedFDeriv_cexp_clm_mul_le g ξ k n x
end GlobalTheory.SchwartzCharMul
