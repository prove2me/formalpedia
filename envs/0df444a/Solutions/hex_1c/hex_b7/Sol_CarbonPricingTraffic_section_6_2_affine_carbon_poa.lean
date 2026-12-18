-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_2_affine_carbon_poa
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:11:53.084241+00:00
-- url     : https://prove2.me/submissions/9403e7bb-5088-46e0-a9f6-d8c2847c8c0c

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_73.hex_eb.Thm_CarbonPricingTraffic_section_3_2_affine_smooth
import Theorems.hex_30.hex_a0.Thm_CarbonPricingTraffic_section_3_2_carbon_inclusive_poa

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (a b ge : E → ℝ)
    (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e) (hge : ∀ e, 0 ≤ ge e) (σ : ℝ) (hσ : 0 ≤ σ) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), (a e * load x e + b e)
    let g0 : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e
    ∀ x ∈ N.WE1 τ g0 σ, ∀ y ∈ N.feasible,
      ∑ ip, τ x ip * x ip + σ * N.G1 g0 x ≤ 4 / 3 * (∑ ip, τ y ip * y ip + σ * N.G1 g0 y) := by
  intro load τ g0 x hx y hy
  let A : N.Path → N.Path → ℝ := fun i k => ∑ e, if uses i e ∧ uses k e then a e else 0
  let bb : N.Flow := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), b e
  have hrepr : ∀ z ip, τ z ip = ∑ k, A ip k * z k + bb ip := by
    intro z ip
    show ∑ e ∈ Finset.univ.filter (uses ip), (a e * load z e + b e) = _
    rw [Finset.sum_add_distrib]
    congr 1
    simp only [load, A, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h1 : uses ip e
    · simp only [h1, if_true, true_and]
      exact Finset.sum_congr rfl fun k _ => by by_cases h2 : uses k e <;> simp [h2]
    · simp [h1]
  have hsym : ∀ i k, A i k = A k i := fun i k =>
    Finset.sum_congr rfl fun e _ => by simp only [and_comm]
  have hpsd : ∀ v : N.Flow, 0 ≤ ∑ i, ∑ k, v i * A i k * v k := by
    intro v
    have e1 : ∑ i, ∑ k, v i * A i k * v k =
        ∑ e, a e * ((∑ i, if uses i e then v i else 0) * (∑ k, if uses k e then v k else 0)) := by
      simp only [A, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : uses i e <;> by_cases h2 : uses k e <;> simp [h1, h2] <;> ring
    rw [e1]
    exact Finset.sum_nonneg fun e _ => mul_nonneg (ha e) (mul_self_nonneg _)
  have hbb : ∀ ip, 0 ≤ bb ip := fun ip => Finset.sum_nonneg fun e _ => hb e
  have hτnn : ∀ z ∈ N.feasible, ∀ ip, 0 ≤ τ z ip := fun z hz ip =>
    Finset.sum_nonneg fun e _ => add_nonneg (mul_nonneg (ha e)
      (Finset.sum_nonneg fun k _ => hz.1 k)) (hb e)
  have hg : ∀ z ∈ N.feasible, ∀ ip, 0 ≤ ∑ k, A ip k * z k + bb ip := fun z hz ip => by
    rw [← hrepr]; exact hτnn z hz ip
  have hs := (section_3_2_affine_smooth N A hsym hpsd bb hbb hg).1
  have hτeq : τ = fun z ip => ∑ k, A ip k * z k + bb ip := funext fun z => funext fun ip => hrepr z ip
  rw [← hτeq] at hs
  have hg0 : ∀ ip, 0 ≤ g0 ip := fun ip => Finset.sum_nonneg fun e _ => hge e
  have h := (section_3_2_carbon_inclusive_poa N τ 1 (1 / 4) hs le_rfl g0 hg0 σ hσ).2 x hx y hy
  norm_num at h
  linarith
