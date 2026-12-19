-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_side_constrained_existence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:08:34.948105+00:00
-- url     : https://prove2.me/submissions/43f72ab2-0812-4689-8c3c-4b331c77adf7

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_b2.hex_0a.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_feasible
import Theorems.hex_8b.hex_42.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_iff_vi

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (C : E → ℝ) :
    let load : N.Flow → E → ℝ := fun z e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), z ip
    (∃ y ∈ N.feasible, ∀ e, load y e ≤ C e) →
    ∃ θ : E → ℝ, (∀ e, 0 ≤ θ e) ∧ ∃ x : N.Flow,
      N.IsWardrop (fun y ip => τ y ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) x ∧
      (∀ e, load x e ≤ C e) ∧ (∀ e, θ e * (load x e - C e) = 0) ∧
      ∀ y ∈ N.feasible, (∀ e, load y e ≤ C e) → ∑ ip, τ x ip * x ip ≤ ∑ ip, τ x ip * y ip := by
  intro load hfeas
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
  obtain ⟨y0, hy0, hy0C⟩ := hfeas
  obtain ⟨θ, h0, x, hxW, hxR, hcs⟩ :=
    section_5_3_market_equilibrium_feasible N τ hτ g' C ⟨y0, hy0, (hR y0).2 hy0C⟩
  have hvi := (section_5_3_market_equilibrium_iff_vi N τ g' C x).1 ⟨θ, h0, hxW, hxR, hcs⟩
  have hW : N.IsWardrop (fun y ip => τ y ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) x := by
    have : x ∈ N.WE τ (Inst.constExt g') θ := hxW
    change N.IsWardrop (Inst.pricedCost τ (Inst.constExt g') θ) x at this
    rwa [hcost] at this
  refine ⟨θ, h0, x, hW, (hR x).1 hxR, fun e => ?_, fun y hy hyC => hvi.2.2 y hy ((hR y).2 hyC)⟩
  have := hcs e
  rwa [htot] at this
