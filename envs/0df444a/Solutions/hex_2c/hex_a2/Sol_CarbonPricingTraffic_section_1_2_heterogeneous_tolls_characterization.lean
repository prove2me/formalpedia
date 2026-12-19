-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_heterogeneous_tolls_characterization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:16:19.783945+00:00
-- url     : https://prove2.me/submissions/7d576469-e7b5-4914-8ba0-7a8e0f5649b2

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_87.hex_fb.Thm_CarbonPricingTraffic_theorem_3_1

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (α : N.I → ℝ)
    (hα : ∀ i, 0 < α i) (τ : N.Flow → N.Flow) (u : N.Flow) (hu : u ∈ N.feasible) :
    (∃ θ : E → ℝ, (∀ e, 0 ≤ θ e) ∧
      N.IsWardrop (fun x ip => τ x ip + α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e) u) ↔
    ∀ x ∈ N.feasible,
      (∀ e, ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip ≤
        ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), u ip) →
      ∑ ip, τ u ip / α ip.1 * u ip ≤ ∑ ip, τ u ip / α ip.1 * x ip := by
  classical
  set g : E → N.Flow → N.Flow := fun e _ ip => if uses ip e then 1 else 0 with hg
  set τ' : N.Flow → N.Flow := fun x ip => τ x ip / α ip.1 with hτ'
  have hload : ∀ (e : E) (x : N.Flow), ∑ ip, g e u ip * x ip =
      ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip := by
    intro e x
    simp only [hg, Finset.sum_filter, ite_mul, one_mul, zero_mul]
  have hext : ∀ e, Inst.totalExt g e u =
      ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), u ip := fun e => hload e u
  -- the scaled priced cost
  have hcost : ∀ (θ : E → ℝ) (x : N.Flow) (ip : N.Path), Inst.pricedCost τ' g θ x ip =
      (τ x ip + α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e) / α ip.1 := by
    intro θ x ip
    have ha := (hα ip.1).ne'
    simp only [Inst.pricedCost, hτ', hg, Finset.sum_filter, mul_ite, mul_one, mul_zero]
    field_simp
  -- Wardrop is invariant under per-commodity positive scaling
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
  have T := theorem_3_1 N τ' g u hu
  have hLP : N.SolvesLP1 τ' g u ↔ ∀ x ∈ N.feasible,
      (∀ e, ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip ≤
        ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), u ip) →
      ∑ ip, τ u ip / α ip.1 * u ip ≤ ∑ ip, τ u ip / α ip.1 * x ip := by
    constructor
    · rintro ⟨_, h⟩ x hx hle
      exact h x hx fun e => by rw [hload e x, hext e]; exact hle e
    · intro h
      exact ⟨hu, fun x hx hle => h x hx fun e => by
        have := hle e; rw [hload e x, hext e] at this; exact this⟩
  rw [← hLP, ← T]
  constructor
  · rintro ⟨θ, hθ, hW⟩
    exact ⟨θ, hθ, (hWiff θ).2 hW⟩
  · rintro ⟨θ, hθ, hW⟩
    exact ⟨θ, hθ, (hWiff θ).1 hW⟩
