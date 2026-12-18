-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_polynomial_approximate_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:54:03.513125+00:00
-- url     : https://prove2.me/submissions/073a965a-43c4-4d19-8485-58b5696d2ace

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_ea.hex_7a.Thm_CarbonPricingTraffic_corollary_4_3_polynomial_sandwich
import Theorems.hex_84.hex_e2.Thm_CarbonPricingTraffic_lemma_4_1_approximate_monotone

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) {E : Type} [Fintype E]
    (δ : E → N.Path → ℝ) (hδ : ∀ e k, 0 ≤ δ e k) (K : Finset ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hK : ∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) (a : ℝ → E → ℝ) (ha : ∀ κ e, 0 ≤ a κ e)
    (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE τ (fun (_ : Unit) => fun x k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => t₁))
    (hx₂ : x₂ ∈ N.WE τ (fun (_ : Unit) => fun x k =>
      ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) (fun _ => t₂)) :
    Inst.totalExt (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () x₂ ≤
      (d + 1) * Inst.totalExt (fun (_ : Unit) => fun x k =>
        ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) () x₁ := by
  obtain ⟨⟨⟨hdiff, hgrad⟩, hconv⟩, hsand⟩ :=
    corollary_4_3_polynomial_sandwich δ hδ K d hK a ha
  have hsub : N.feasible ⊆ Set.Ici (0 : N.Flow) := fun z hz => (fun ip => hz.1 ip : (0 : N.Flow) ≤ z)
  have hpot : IsConvexPotential N.feasible
      (fun x : N.Flow => ∑ κ ∈ K, ∑ e, a κ e / (κ + 1) * (∑ k, δ e k * x k) ^ (κ + 1))
      (fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)) :=
    ⟨⟨hdiff, fun x hx => hgrad x (hsub hx)⟩, hconv⟩
  exact lemma_4_1_approximate_monotone N τ Φ hΦ _ _ hpot d hd
    (fun x hx => hsand x (hsub hx)) t₁ t₂ ht₁ ht x₁ x₂ hx₁ hx₂
