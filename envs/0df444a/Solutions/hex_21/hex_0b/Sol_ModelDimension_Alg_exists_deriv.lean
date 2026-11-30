-- Prove2me | solution 1 for ModelDimension.Alg.exists_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:45:51.121513+00:00
-- url     : https://prove2.me/submissions/84601530-e2ed-4de3-8a8a-c7ed64308a46

import Mathlib
import Definitions.hex_a5.hex_15.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EventuallyRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Filter Topology
open ModelDimension ModelDimension.Alg
variable {K : Type} [NormedField K]
namespace ModelDimension.Alg
theorem _root_.solution (α : K) (ε : ℝ) (hε : 0 < ε) (m : ℕ) (c : ℝ) (hc : 0 < c) : ∃ δ > 0, ∀ P : ℤ[X],
    c ≤ ‖aeval α (derivative^[m] P)‖ → ‖aeval α P‖ < δ →
      ∃ Q : ℤ[X], ‖aeval α Q‖ < ε * ‖aeval α (derivative Q)‖ ^ 2 := by
  by_cases H : ∃ Q : ℤ[X], ‖aeval α Q‖ < ε * ‖aeval α (derivative Q)‖ ^ 2
  · exact ⟨1, one_pos, fun _ _ _ => H⟩
  · push_neg at H
    have key : ∀ m : ℕ, ∀ c : ℝ, 0 < c → ∃ δ > 0, ∀ P : ℤ[X],
        ‖aeval α P‖ < δ → ‖aeval α (derivative^[m] P)‖ < c := by
      intro m
      induction m with
      | zero =>
        intro c hc
        exact ⟨c, hc, fun P hP => by simpa using hP⟩
      | succ m ih =>
        intro c hc
        obtain ⟨δ₁, hδ₁, h₁⟩ := ih c hc
        refine ⟨ε * δ₁ ^ 2, by positivity, fun P hP => ?_⟩
        rw [Function.iterate_succ_apply]
        apply h₁
        by_contra hle
        push_neg at hle
        have h2 : δ₁ ^ 2 ≤ ‖aeval α (derivative P)‖ ^ 2 := pow_le_pow_left₀ hδ₁.le hle 2
        have h3 := H P
        have h4 := mul_le_mul_of_nonneg_left h2 hε.le
        linarith
    obtain ⟨δ, hδ, hP⟩ := key m c hc
    exact ⟨δ, hδ, fun P h1 h2 => absurd h1 (not_le.mpr (hP P h2))⟩
end ModelDimension.Alg
