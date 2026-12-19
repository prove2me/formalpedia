-- Prove2me | solution 1 for CarbonPricingTraffic.remark_4_1_minimal_scaling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:43:18.487782+00:00
-- url     : https://prove2.me/submissions/72c5ab2d-784b-4704-8ff8-aef9047a66ab

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_da.hex_11.Thm_CarbonPricingTraffic_lemma_5_6_minimal_price_general

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (g0 : J → N.Path → ℝ) (w : J → ℝ) (b : ℝ)
    (hb : ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ N.WE τ (Inst.constExt g0) (t • w),
      ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x ≤ b) :
    ∃ t₀ : ℝ, (0 ≤ t₀ ∧ ∃ x ∈ N.WE τ (Inst.constExt g0) (t₀ • w),
        ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x ≤ b) ∧
      ∀ t : ℝ, 0 ≤ t → (∃ x ∈ N.WE τ (Inst.constExt g0) (t • w),
        ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x ≤ b) → t₀ ≤ t := by
  set gw : N.Path → ℝ := fun ip => ∑ j, w j * g0 j ip with hgw
  set g : N.Flow → N.Flow := fun _ => gw with hg
  have hWE : ∀ t : ℝ, N.WE τ (Inst.constExt g0) (t • w) =
      N.WE τ (fun (_ : Unit) => g) (fun _ => t) := by
    intro t
    have hc : Inst.pricedCost τ (Inst.constExt g0) (t • w) =
        Inst.pricedCost τ (fun (_ : Unit) => g) (fun _ => t) := by
      funext x ip
      simp only [Inst.pricedCost, Inst.constExt, g, gw, Finset.univ_unique,
        Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    unfold Inst.WE
    rw [hc]
  have hG : ∀ x : N.Flow, Inst.totalExt (fun (_ : Unit) => g) () x =
      ∑ j, w j * Inst.totalExt (Inst.constExt g0) j x := by
    intro x
    simp only [Inst.totalExt, Inst.constExt, g, gw, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ip _ => by ring
  have hgc : ContinuousOn g N.feasible := continuousOn_const
  have hb' : ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
      Inst.totalExt (fun (_ : Unit) => g) () x ≤ b := by
    obtain ⟨t, ht, x, hx, hxb⟩ := hb
    exact ⟨t, ht, x, by rw [← hWE]; exact hx, by rw [hG]; exact hxb⟩
  obtain ⟨t₀, ⟨ht₀, x₀, hx₀, hx₀b⟩, hmin⟩ := lemma_5_6_minimal_price_general N τ hτ g hgc b hb'
  refine ⟨t₀, ⟨ht₀, x₀, by rw [hWE]; exact hx₀, by rw [← hG]; exact hx₀b⟩, fun t ht h => ?_⟩
  obtain ⟨x, hx, hxb⟩ := h
  exact hmin t ht ⟨x, by rw [← hWE]; exact hx, by rw [hG]; exact hxb⟩
