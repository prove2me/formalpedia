-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_heterogeneous_capped_tolls
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:26:22.737024+00:00
-- url     : https://prove2.me/submissions/258c202e-01f2-4c8b-a32d-29f00b71080d

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_49.hex_46.Thm_CarbonPricingTraffic_section_1_2_capped_prices_implementable

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (α : N.I → ℝ)
    (hα : ∀ i, 0 < α i) (κ : E → ℝ) (hκ : ∀ e, 0 ≤ κ e) (τ : N.Flow → N.Flow) (u : N.Flow)
    (hu : u ∈ N.feasible) :
    (∃ θ : E → ℝ, (∀ e, 0 ≤ θ e ∧ θ e ≤ κ e) ∧
      N.IsWardrop (fun x ip => τ x ip + α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e) u) ↔
    ∀ x ∈ N.feasible, ∑ ip, τ u ip / α ip.1 * u ip ≤ ∑ ip, τ u ip / α ip.1 * x ip +
      ∑ e, κ e * max 0 (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip -
        ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), u ip) := by
  classical
  set g : E → N.Flow → N.Flow := fun e _ ip => if uses ip e then 1 else 0 with hg
  set τ' : N.Flow → N.Flow := fun x ip => τ x ip / α ip.1 with hτ'
  have hload : ∀ (e : E) (x : N.Flow), ∑ ip, g e u ip * x ip =
      ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip := by
    intro e x
    simp only [hg, Finset.sum_filter, ite_mul, one_mul, zero_mul]
  have hext : ∀ e, Inst.totalExt g e u =
      ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), u ip := fun e => hload e u
  have hcost : ∀ (θ : E → ℝ) (x : N.Flow) (ip : N.Path), Inst.pricedCost τ' g θ x ip =
      (τ x ip + α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e) / α ip.1 := by
    intro θ x ip
    have ha := (hα ip.1).ne'
    simp only [Inst.pricedCost, hτ', hg, Finset.sum_filter, mul_ite, mul_one, mul_zero]
    field_simp
  have hWiff : ∀ θ : E → ℝ, N.IsWardrop (Inst.pricedCost τ' g θ) u ↔
      N.IsWardrop (fun x ip => τ x ip + α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e) u := by
    intro θ
    constructor
    · rintro ⟨hf, hw⟩
      refine ⟨hf, fun i p q hp => ?_⟩
      have h := hw i p q hp
      rw [hcost, hcost] at h
      exact (div_le_div_iff_of_pos_right (hα i)).1 h
    · rintro ⟨hf, hw⟩
      refine ⟨hf, fun i p q hp => ?_⟩
      rw [hcost, hcost]
      exact div_le_div_of_nonneg_right (hw i p q hp) (hα i).le
  have T := section_1_2_capped_prices_implementable N τ' g κ hκ u hu
  have hR : ∀ x : N.Flow, (∑ e, κ e * max 0 (∑ ip, g e u ip * x ip - Inst.totalExt g e u)) =
      ∑ e, κ e * max 0 (∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip -
        ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), u ip) := by
    intro x
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hload e x, hext e]
  constructor
  · rintro ⟨θ, hθ, hW⟩
    have := T.1 ⟨θ, hθ, (hWiff θ).2 hW⟩
    intro x hx
    rw [← hR x]; exact this x hx
  · intro h
    obtain ⟨θ, hθ, hW⟩ := T.2 fun x hx => by rw [hR x]; exact h x hx
    exact ⟨θ, hθ, (hWiff θ).1 hW⟩
