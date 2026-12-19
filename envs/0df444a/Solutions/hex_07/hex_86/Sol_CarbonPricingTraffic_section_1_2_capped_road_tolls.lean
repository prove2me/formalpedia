-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_capped_road_tolls
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:04:53.188657+00:00
-- url     : https://prove2.me/submissions/f642f37b-faf2-4c87-80ee-721651b7b0d5

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_49.hex_46.Thm_CarbonPricingTraffic_section_1_2_capped_prices_implementable

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (α : N.I → ℝ) (κ : E → ℝ)
    (hκ : ∀ e, 0 ≤ κ e) (τ : N.Flow → N.Flow) (u : N.Flow) (hu : u ∈ N.feasible) :
    (∃ θ : E → ℝ, (∀ e, 0 ≤ θ e ∧ θ e ≤ κ e) ∧
      N.IsWardrop (fun x ip => τ x ip + α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e) u) ↔
    ∀ x ∈ N.feasible, ∑ ip, τ u ip * u ip ≤ ∑ ip, τ u ip * x ip +
      ∑ e, κ e * max 0 (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), α ip.1 * x ip -
        ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), α ip.1 * u ip) := by
  classical
  set g : E → N.Flow → N.Flow := fun e _ ip => if uses ip e then α ip.1 else 0 with hg
  have hcost : ∀ θ : E → ℝ, Inst.pricedCost τ g θ =
      fun x ip => τ x ip + α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e := by
    intro θ
    funext x ip
    simp only [Inst.pricedCost, hg, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  have hload : ∀ (e : E) (x : N.Flow), ∑ ip, g e u ip * x ip =
      ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), α ip.1 * x ip := by
    intro e x
    simp only [hg, Finset.sum_filter, ite_mul, zero_mul]
  have hext : ∀ e, Inst.totalExt g e u =
      ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), α ip.1 * u ip := fun e => hload e u
  have T := section_1_2_capped_prices_implementable N τ g κ hκ u hu
  have hR : ∀ x : N.Flow, (∑ e, κ e * max 0 (∑ ip, g e u ip * x ip - Inst.totalExt g e u)) =
      ∑ e, κ e * max 0 (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), α ip.1 * x ip -
        ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), α ip.1 * u ip) := by
    intro x
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hload e x, hext e]
  constructor
  · rintro ⟨θ, hθ, hW⟩
    have := T.1 ⟨θ, hθ, by rw [hcost]; exact hW⟩
    intro x hx
    rw [← hR x]; exact this x hx
  · intro h
    obtain ⟨θ, hθ, hW⟩ := T.2 fun x hx => by rw [hR x]; exact h x hx
    exact ⟨θ, hθ, by rw [hcost] at hW; exact hW⟩
