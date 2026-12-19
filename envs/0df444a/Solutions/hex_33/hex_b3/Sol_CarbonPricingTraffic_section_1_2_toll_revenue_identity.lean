-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_toll_revenue_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:03:15.048713+00:00
-- url     : https://prove2.me/submissions/9d263bee-2dc9-459a-bdbd-23e636837324

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (τ : N.Flow → N.Flow)
    (u : N.Flow) (θ : E → ℝ)
    (hθ : N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) u) :
    ∑ e, θ e * ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), u ip =
      ∑ i, N.d i * Finset.univ.inf' Finset.univ_nonempty
          (fun p : N.P i => τ u ⟨i, p⟩ + ∑ e ∈ Finset.univ.filter (uses ⟨i, p⟩), θ e) -
        ∑ ip, τ u ip * u ip := by
  set c : N.Path → ℝ := fun ip => τ u ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e with hc
  set π : N.I → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => c ⟨i, p⟩)
    with hπ
  have hused : ∀ (i : N.I) (p : N.P i), 0 < u ⟨i, p⟩ → c ⟨i, p⟩ = π i := by
    intro i p hp
    refine le_antisymm (Finset.le_inf' _ _ fun q _ => hθ.2 i p q hp) ?_
    exact Finset.inf'_le _ (Finset.mem_univ p)
  have hcu : ∑ ip, c ip * u ip = ∑ i, N.d i * π i := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ p : N.P i, c ⟨i, p⟩ * u ⟨i, p⟩ = π i * u ⟨i, p⟩ := by
      intro p
      rcases (hθ.1.1 ⟨i, p⟩).lt_or_eq with h | h
      · rw [hused i p h]
      · rw [← h, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl fun p _ => this p, ← Finset.mul_sum, hθ.1.2 i, mul_comm]
  have hexch : ∑ ip, (∑ e ∈ Finset.univ.filter (uses ip), θ e) * u ip =
      ∑ e, θ e * ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), u ip := by
    simp only [Finset.sum_mul, Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun ip _ => ?_
    split_ifs <;> simp
  have hsplit : ∑ ip, c ip * u ip = ∑ ip, τ u ip * u ip +
      ∑ ip, (∑ e ∈ Finset.univ.filter (uses ip), θ e) * u ip := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ip _ => by simp only [hc]; ring
  show _ = ∑ i, N.d i * π i - _
  linarith [hcu, hexch, hsplit]
