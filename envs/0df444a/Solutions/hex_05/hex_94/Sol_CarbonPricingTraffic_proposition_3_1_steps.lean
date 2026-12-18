-- Prove2me | solution 1 for CarbonPricingTraffic.proposition_3_1_steps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:21:29.011068+00:00
-- url     : https://prove2.me/submissions/42e0a2f0-7327-42e4-9f89-f1f450c8ac52

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) :
    (∀ price : Unit → ℝ, 0 ≤ price () →
      N.WE τ (fun _ : Unit => τ) price = {x | N.IsWardrop τ x}) ∧
    (∀ x : N.Flow, Inst.totalExt (fun _ : Unit => τ) () x = ∑ ip, τ x ip * x ip) ∧
    (∀ a m σ : ℝ, 0 < m → (∀ δ : ℝ, 0 < δ → a / (m + δ) ≤ σ) → a / m ≤ σ) := by
  refine ⟨?_, fun x => rfl, ?_⟩
  · intro price hp
    ext x
    simp only [Inst.WE, Set.mem_setOf_eq, Inst.IsWardrop]
    have hc : ∀ ip, Inst.pricedCost τ (fun _ : Unit => τ) price x ip = (1 + price ()) * τ x ip := by
      intro ip
      simp only [Inst.pricedCost, Finset.univ_unique, Finset.sum_singleton]
      ring
    have h1 : 0 < 1 + price () := by linarith
    constructor
    · rintro ⟨hf, h⟩
      refine ⟨hf, fun i p q hpos => ?_⟩
      have := h i p q hpos
      rw [hc, hc] at this
      exact le_of_mul_le_mul_left this h1
    · rintro ⟨hf, h⟩
      refine ⟨hf, fun i p q hpos => ?_⟩
      rw [hc, hc]
      exact mul_le_mul_of_nonneg_left (h i p q hpos) h1.le
  · intro a m σ hm h
    have key : ∀ δ : ℝ, 0 < δ → a ≤ σ * m + σ * δ := by
      intro δ hδ
      have := h δ hδ
      rw [div_le_iff₀ (by linarith)] at this
      linarith
    have ham : a ≤ σ * m := by
      rcases le_or_gt σ 0 with hs | hs
      · have := key 1 one_pos
        linarith
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        have := key (ε / σ) (div_pos hε hs)
        rw [mul_div_cancel₀ ε hs.ne'] at this
        exact this
    rw [div_le_iff₀ hm]
    linarith
