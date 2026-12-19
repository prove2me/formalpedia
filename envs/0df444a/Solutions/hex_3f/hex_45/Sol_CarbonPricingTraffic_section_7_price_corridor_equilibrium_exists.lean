-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_equilibrium_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:48:41.496661+00:00
-- url     : https://prove2.me/submissions/bd044295-0b2c-466e-9990-145523417ddc

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_04.hex_74.Thm_CarbonPricingTraffic_section_5_3_capped_market_equilibrium

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (g : J → N.Path → ℝ) (B : J → ℝ)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlohi : ∀ j, lo j ≤ hi j) :
    ∃ ls : J → ℝ, (∀ j, lo j ≤ ls j ∧ ls j ≤ hi j) ∧ ∃ x ∈ N.WE τ (Inst.constExt g) ls,
      (∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j x) ∧
      (∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j x ≤ B j) := by
  set c : J → ℝ := fun j => hi j - lo j with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => by simp only [hc]; linarith [hlohi j]
  set v : N.Flow := fun ip => ∑ j, lo j * g j ip with hv
  set τ' : N.Flow → N.Flow := fun x => τ x + v with hτ'
  set g' : J → N.Flow → N.Flow := fun j _ ip => c j * g j ip with hg'
  have hτ'c : ContinuousOn τ' N.feasible := hτ.add continuousOn_const
  have hg'c : ∀ j, ContinuousOn (g' j) N.feasible := fun j => continuousOn_const
  obtain ⟨pr, hpr, x, hx, hcond⟩ :=
    section_5_3_capped_market_equilibrium N τ' hτ'c g' hg'c (fun j => c j * B j) 1 one_pos
  set ls : J → ℝ := fun j => lo j + c j * pr j with hls
  have hcost : Inst.pricedCost τ' g' pr = Inst.pricedCost τ (Inst.constExt g) ls := by
    funext y ip
    simp only [Inst.pricedCost, hτ', hv, hg', hls, Inst.constExt, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
    rw [add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by ring
  have hxWE : x ∈ N.WE τ (Inst.constExt g) ls := by
    have : x ∈ N.WE τ' g' pr := hx
    simp only [Inst.WE, Set.mem_setOf_eq] at this ⊢
    rwa [hcost] at this
  have hG' : ∀ j, Inst.totalExt g' j x = c j * Inst.totalExt (Inst.constExt g) j x := by
    intro j
    simp only [Inst.totalExt, hg', Inst.constExt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ip _ => by ring
  refine ⟨ls, fun j => ⟨?_, ?_⟩, x, hxWE, fun j hj => ?_, fun j hj => ?_⟩
  · simp only [hls]; nlinarith [hc0 j, (hpr j).1]
  · simp only [hls, hc]; nlinarith [hc0 j, (hpr j).2, (hpr j).1]
  · have hpos : 0 < c j * pr j := by simp only [hls] at hj; linarith
    have hcj : 0 < c j := by
      rcases (hc0 j).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at hpos; exact absurd hpos (lt_irrefl 0)
    have hprj : pr j ≠ 0 := by
      intro h; rw [h, mul_zero] at hpos; exact lt_irrefl 0 hpos
    have hnot : ¬ Inst.totalExt g' j x < c j * B j := fun h => hprj ((hcond j).1 h)
    push Not at hnot
    rw [hG' j] at hnot
    exact le_of_mul_le_mul_left hnot hcj
  · have hlt : c j * pr j < c j := by simp only [hls, hc] at hj ⊢; linarith
    have hcj : 0 < c j := by nlinarith [(hpr j).2, (hpr j).1, hc0 j]
    have hpr1 : pr j ≠ 1 := by
      intro h; rw [h, mul_one] at hlt; exact lt_irrefl _ hlt
    have hnot : ¬ c j * B j < Inst.totalExt g' j x := fun h => hpr1 ((hcond j).2 h)
    push Not at hnot
    rw [hG' j] at hnot
    exact le_of_mul_le_mul_left hnot hcj
