-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_side_constrained_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:07:49.861676+00:00
-- url     : https://prove2.me/submissions/0c622870-fd9f-475f-8a8a-7302b38bbeaa

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_8b.hex_42.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_iff_vi

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (τ : N.Flow → N.Flow)
    (C : E → ℝ) (x : N.Flow) :
    let load : N.Flow → E → ℝ := fun z e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), z ip
    (∃ θ : E → ℝ, (∀ e, 0 ≤ θ e) ∧
        N.IsWardrop (fun y ip => τ y ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) x ∧
        (∀ e, load x e ≤ C e) ∧ ∀ e, θ e * (load x e - C e) = 0) ↔
      (x ∈ N.feasible ∧ (∀ e, load x e ≤ C e) ∧
        ∀ y ∈ N.feasible, (∀ e, load y e ≤ C e) → ∑ ip, τ x ip * x ip ≤ ∑ ip, τ x ip * y ip) := by
  intro load
  let g' : E → N.Path → ℝ := fun e ip => if uses ip e then 1 else 0
  have htot : ∀ (e : E) (y : N.Flow), Inst.totalExt (Inst.constExt g') e y = load y e := by
    intro e y
    simp only [Inst.totalExt, Inst.constExt, g', ite_mul, one_mul, zero_mul, load]
    rw [Finset.sum_filter]
  have hcost : ∀ θ : E → ℝ, Inst.pricedCost τ (Inst.constExt g') θ =
      (fun y ip => τ y ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) := by
    intro θ
    funext y ip
    simp only [Inst.pricedCost, Inst.constExt, g', mul_ite, mul_one, mul_zero]
    rw [Finset.sum_filter]
  have hR : ∀ y : N.Flow, N.Respects (Inst.constExt g') C y ↔ ∀ e, load y e ≤ C e := by
    intro y
    simp only [Inst.Respects, htot]
  have M := section_5_3_market_equilibrium_iff_vi N τ g' C x
  have hWE : ∀ θ : E → ℝ, x ∈ N.WE τ (Inst.constExt g') θ ↔
      N.IsWardrop (fun y ip => τ y ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) x := by
    intro θ
    show N.IsWardrop (Inst.pricedCost τ (Inst.constExt g') θ) x ↔ _
    rw [hcost]
  constructor
  · rintro ⟨θ, h0, hW, hC, hcs⟩
    have := M.1 ⟨θ, h0, (hWE θ).2 hW, (hR x).2 hC, fun e => by rw [htot]; exact hcs e⟩
    exact ⟨this.1, (hR x).1 this.2.1, fun y hy hyC => this.2.2 y hy ((hR y).2 hyC)⟩
  · rintro ⟨hF, hC, hvi⟩
    obtain ⟨θ, h0, hW, hRx, hcs⟩ := M.2 ⟨hF, (hR x).2 hC, fun y hy hyR => hvi y hy ((hR y).1 hyR)⟩
    exact ⟨θ, h0, (hWE θ).1 hW, hC, fun e => by have := hcs e; rw [htot] at this; exact this⟩
