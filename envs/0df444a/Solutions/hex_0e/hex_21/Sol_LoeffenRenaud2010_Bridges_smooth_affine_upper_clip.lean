-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.smooth_affine_upper_clip
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:49:58.736453+00:00
-- url     : https://prove2.me/submissions/7753b08b-d109-4e68-87da-53a8d32e11ac

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set
open scoped ContDiff
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (S K L M : ℝ) (hK : 0 ≤ K) (hLM : L ≤ M)
    (hC : ContDiff ℝ 2 w) (hA : ∀ t ≤ -L, w t = S+K*t) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧
      (∀ t ≥ -M, f t=w t) ∧ (∀ t ≤ -M-1, f t=S-K*M) ∧
      (∀ t, w t ≤ f t) ∧ (∀ t < -M, f t-w t ≤ K*(-t+max 0 (-M))) := by
  let d := fun t => -t-M
  let c := Real.smoothTransition ∘ d
  let f := fun t => w t + c t*(K*d t)
  have hc : ContDiff ℝ 2 c := Real.smoothTransition.contDiff.comp (by unfold d; fun_prop)
  have hf : ContDiff ℝ 2 f := by
    unfold f
    exact hC.add (hc.mul (by unfold d; fun_prop))
  have he (t : ℝ) (ht : -M ≤ t) : f t=w t := by
    have H : c t=0 := Real.smoothTransition.zero_of_nonpos (by dsimp [d]; linarith)
    simp [f,H]
  refine ⟨f,hf,he,?_ ,?_ ,?_⟩
  · intro t ht
    have H : c t=1 := Real.smoothTransition.one_of_one_le (by dsimp [d]; linarith)
    dsimp [f]
    rw [H,hA t (by linarith)]
    dsimp [d]
    ring
  · intro t
    by_cases ht : -M ≤ t
    · rw [he t ht]
    · exact le_add_of_nonneg_right
        (mul_nonneg (Real.smoothTransition.nonneg _) (mul_nonneg hK (by dsimp [d]; linarith)))
  · intro t ht
    dsimp [f]
    rw [add_sub_cancel_left]
    have hd : 0 ≤ K*d t := mul_nonneg hK (by dsimp [d]; linarith)
    have hC1 : c t ≤ 1 := Real.smoothTransition.le_one _
    refine (mul_le_of_le_one_left hd hC1).trans (mul_le_mul_of_nonneg_left ?_ hK)
    dsimp [d]
    linarith [le_max_right (0 : ℝ) (-M)]
