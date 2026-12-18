-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_cost_effective_abatement_networks
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:54:36.988501+00:00
-- url     : https://prove2.me/submissions/f13fa1b7-a247-4188-a691-f0411e6eb634

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_73.hex_eb.Thm_CarbonPricingTraffic_section_3_2_affine_smooth
import Theorems.hex_be.hex_0d.Thm_CarbonPricingTraffic_section_6_1_bpr_carbon_poa
import Theorems.hex_96.hex_d1.Thm_CarbonPricingTraffic_section_7_cost_effective_abatement

open CarbonPricingTraffic in
theorem solution (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (g0 : N.Path → ℝ) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    (∀ a b : E → ℝ, (∀ e, 0 ≤ a e) → (∀ e, 0 ≤ b e) →
      let τ : N.Flow → N.Flow := fun x ip =>
        ∑ e ∈ Finset.univ.filter (uses ip), (a e * load x e + b e)
      ∀ t : ℝ, 0 ≤ t → ∀ x ∈ N.WE1 τ g0 t, ∀ y ∈ N.feasible, N.G1 g0 y ≤ N.G1 g0 x →
        ∑ ip, τ x ip * x ip ≤ 4 / 3 * ∑ ip, τ y ip * y ip) ∧
    (∀ A B C : E → ℝ, (∀ e, 0 ≤ A e) → (∀ e, 0 ≤ B e) → (∀ e, 0 < C e) →
      let τ : N.Flow → N.Flow := fun x ip =>
        ∑ e ∈ Finset.univ.filter (uses ip), A e * (1 + B e * (load x e / C e) ^ 4)
      ∀ t : ℝ, 0 ≤ t → ∀ x ∈ N.WE1 τ g0 t, ∀ y ∈ N.feasible, N.G1 g0 y ≤ N.G1 g0 x →
        ∑ ip, τ x ip * x ip ≤ 1 / (1 - 4 / 5 * (5 : ℝ) ^ (-(1 / 4 : ℝ))) * ∑ ip, τ y ip * y ip) := by
  intro load
  refine ⟨fun a b ha hb => ?_, fun A B C hA hB hC => ?_⟩
  · intro τ t ht x hx y hy hG
    let Am : N.Path → N.Path → ℝ := fun i k => ∑ e, if uses i e ∧ uses k e then a e else 0
    let bb : N.Flow := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), b e
    have hrepr : ∀ z ip, τ z ip = ∑ k, Am ip k * z k + bb ip := by
      intro z ip
      show ∑ e ∈ Finset.univ.filter (uses ip), (a e * load z e + b e) = _
      rw [Finset.sum_add_distrib]
      congr 1
      simp only [load, Am, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : uses ip e
      · simp only [h1, if_true, true_and]
        exact Finset.sum_congr rfl fun k _ => by by_cases h2 : uses k e <;> simp [h2]
      · simp [h1]
    have hsym : ∀ i k, Am i k = Am k i := fun i k =>
      Finset.sum_congr rfl fun e _ => by simp only [and_comm]
    have hpsd : ∀ v : N.Flow, 0 ≤ ∑ i, ∑ k, v i * Am i k * v k := by
      intro v
      have e1 : ∑ i, ∑ k, v i * Am i k * v k =
          ∑ e, a e * ((∑ i, if uses i e then v i else 0) * (∑ k, if uses k e then v k else 0)) := by
        simp only [Am, Finset.mul_sum, Finset.sum_mul]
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
    have hg : ∀ z ∈ N.feasible, ∀ ip, 0 ≤ ∑ k, Am ip k * z k + bb ip := fun z hz ip => by
      rw [← hrepr]; exact hτnn z hz ip
    have hs := (section_3_2_affine_smooth N Am hsym hpsd bb hbb hg).1
    have hτeq : τ = fun z ip => ∑ k, Am ip k * z k + bb ip :=
      funext fun z => funext fun ip => hrepr z ip
    rw [← hτeq] at hs
    have h := (section_7_cost_effective_abatement N τ 1 (1 / 4) hs g0 t x hx y hy).2 ht hG
    norm_num at h
    linarith
  · intro τ t ht x hx y hy hG
    have hs : IsSmooth N τ 1 (4 / 5 * (5 : ℝ) ^ (-(1 / 4 : ℝ))) :=
      (section_6_1_bpr_carbon_poa N uses A B C (fun _ => 0) hA hB hC (fun _ => le_rfl) 0 le_rfl).1
    have h := (section_7_cost_effective_abatement N τ 1 _ hs g0 t x hx y hy).2 ht hG
    simpa using h
