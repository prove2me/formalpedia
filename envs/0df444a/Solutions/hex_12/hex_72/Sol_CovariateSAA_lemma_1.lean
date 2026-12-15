-- Prove2me | solution 1 for CovariateSAA.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:07:57.712561+00:00
-- url     : https://prove2.me/submissions/5f8e6356-b120-4304-982d-049135615e20

import Mathlib
import Definitions.hex_84.hex_65.Def_ResidualsDRO_Wass_Setting
import Definitions.hex_67.hex_fa.Def_CovariateSAA_Assumptions

open CovariateSAA

lemma proj_nonexp_aux {dy : ℕ} (𝒴 : Set (Vec dy)) (proj : Vec dy → Vec dy)
    (h𝒴 : Convex ℝ 𝒴) (hproj : ResidualsDRO.Wass.IsNearestPointProj 𝒴 proj)
    (v y : Vec dy) (hy : y ∈ 𝒴) : ‖proj v - y‖ ≤ ‖v - y‖ := by
  obtain ⟨hp, hmin⟩ := hproj v
  have hne : Nonempty 𝒴 := ⟨⟨y, hy⟩⟩
  have heq : ‖v - proj v‖ = ⨅ w : 𝒴, ‖v - (w : Vec dy)‖ := by
    apply le_antisymm
    · exact le_ciInf (fun w => hmin w w.2)
    · exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨proj v, hp⟩ : 𝒴)
  have key := (norm_eq_iInf_iff_real_inner_le_zero h𝒴 hp).1 heq y hy
  have h1 : ‖v - y‖ ^ 2 = ‖v - proj v‖ ^ 2 + ‖proj v - y‖ ^ 2
      + 2 * inner ℝ (v - proj v) (proj v - y) := by
    have : v - y = (v - proj v) + (proj v - y) := by abel
    rw [this, norm_add_sq_real]; ring
  have h2 : inner ℝ (v - proj v) (proj v - y) = - inner ℝ (v - proj v) (y - proj v) := by
    rw [← inner_neg_right]; congr 1; abel
  have h3 : ‖proj v - y‖ ^ 2 ≤ ‖v - y‖ ^ 2 := by nlinarith [sq_nonneg ‖v - proj v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h3

theorem solution {dx dy dz : ℕ} {Ω : Type*} (D : Data dx dy Ω) (c : Vec dz → Vec dy → ℝ)
    (Z : Set (Vec dz)) (𝒴 : Set (Vec dy)) (proj : Vec dy → Vec dy)
    (h𝒴 : Convex ℝ 𝒴) (hproj : ResidualsDRO.Wass.IsNearestPointProj 𝒴 proj)
    (L : Vec dz → ℝ) (hA1 : Assumption1 c Z 𝒴 L)
    (x : Vec dx) (n : ℕ) (ω : Ω) (hFI : ∀ i : Fin n, fiScenario D x ω i ∈ 𝒴) :
    ∀ z ∈ Z, |gER D c proj x n ω z - gFI D c x n ω z| ≤
      sSup (L '' Z) * empMean n (fun i => ‖epsTilde D x n ω i‖) := by
  intro z hz
  obtain ⟨hbdd, hL0, hlip⟩ := hA1
  have hLz : L z ≤ sSup (L '' Z) := le_csSup hbdd ⟨z, hz, rfl⟩
  have hterm : ∀ i : Fin n, |c z (proj (erScenario D x n ω i)) - c z (fiScenario D x ω i)| ≤
      L z * ‖epsTilde D x n ω i‖ := by
    intro i
    have hp := (hproj (erScenario D x n ω i)).1
    calc _ ≤ L z * ‖proj (erScenario D x n ω i) - fiScenario D x ω i‖ := hlip z hz _ (hFI i) _ hp
      _ ≤ L z * ‖epsTilde D x n ω i‖ := by
        apply mul_le_mul_of_nonneg_left _ (hL0 z hz)
        exact proj_nonexp_aux 𝒴 proj h𝒴 hproj _ _ (hFI i)
  unfold gER gFI empMean
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)]
  calc (n:ℝ)⁻¹ * |∑ i, (c z (proj (erScenario D x n ω i)) - c z (fiScenario D x ω i))|
      ≤ (n:ℝ)⁻¹ * ∑ i, L z * ‖epsTilde D x n ω i‖ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hterm i)
    _ ≤ (n:ℝ)⁻¹ * ∑ i, sSup (L '' Z) * ‖epsTilde D x n ω i‖ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right hLz (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring
