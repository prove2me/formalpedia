-- Prove2me | solution 1 for FoundationsML.ModelSelection.rademacher_complexity_mono_binary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:45:30.870842+00:00
-- url     : https://prove2.me/submissions/53168bd6-9440-4f8d-b9ec-da33e18859ea

import Mathlib
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2

open MeasureTheory

namespace FoundationsML.ModelSelection.RMAux
open FoundationsML.ModelSelection

lemma sum_sign_eq_zero {m : ℕ} (i : Fin m) :
    ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) = 0 := by
  have hinv : Function.Involutive (fun σ : Fin m → Bool => fun j => !σ j) := by
    intro σ; funext j; simp
  have h := Fintype.sum_equiv (hinv.toPerm _) (fun σ : Fin m → Bool => (if σ i then (1 : ℝ) else -1))
    (fun σ => -(if σ i then (1 : ℝ) else -1)) (by
      intro σ; simp only [Function.Involutive.coe_toPerm]
      rcases Bool.eq_false_or_eq_true (σ i) with h | h <;> simp [h])
  rw [Finset.sum_neg_distrib] at h
  linarith

lemma sum_lin_eq_zero {X : Type*} {m : ℕ} (S : Fin m → X) (g : X → ℝ) :
    ∑ σ : Fin m → Bool, (1 / (m : ℝ)) * ∑ i, (if σ i then (1 : ℝ) else -1) * g (S i) = 0 := by
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_sign_eq_zero, zero_mul, Finset.sum_const_zero, mul_zero]

lemma erc_nonneg {X : Type*} {m : ℕ} (H : Set (X → ℝ)) (hne : H.Nonempty)
    (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1) (S : Fin m → X) :
    0 ≤ EmpiricalRademacherComplexity H S := by
  unfold EmpiricalRademacherComplexity
  obtain ⟨h0, hh0⟩ := hne
  apply mul_nonneg (by positivity)
  rw [← sum_lin_eq_zero S h0]
  apply Finset.sum_le_sum; intro σ _
  refine le_csSup ?_ (Set.mem_image_of_mem _ hh0)
  refine ⟨∑ i : Fin m, (1 / (m : ℝ)), ?_⟩
  rintro y ⟨p, hp, rfl⟩
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  have : 0 ≤ 1 / (m : ℝ) := by positivity
  rcases hH p hp (S i) with h | h <;> split_ifs <;> rw [h] <;> nlinarith

lemma inner_le_one {X : Type*} {m : ℕ} (S : Fin m → X) (σ : Fin m → Bool) (p : X → ℝ)
    (hp : ∀ x, p x = 1 ∨ p x = -1) :
    (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * p (S i) ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have : ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * p (S i) ≤ ∑ _i : Fin m, (1 : ℝ) := by
      apply Finset.sum_le_sum; intro i _
      rcases hp (S i) with h | h <;> split_ifs <;> rw [h] <;> norm_num
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    rw [div_mul_eq_mul_div, one_mul, div_le_one hm']; exact this

lemma bdd_img {X : Type*} {m : ℕ} (H : Set (X → ℝ)) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1)
    (S : Fin m → X) (σ : Fin m → Bool) :
    BddAbove ((fun g : X → ℝ =>
      (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) '' H) := by
  refine ⟨1, ?_⟩
  rintro y ⟨p, hp, rfl⟩
  exact inner_le_one S σ p (hH p hp)

lemma erc_le_one {X : Type*} {m : ℕ} (H : Set (X → ℝ)) (hne : H.Nonempty)
    (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1) (S : Fin m → X) :
    EmpiricalRademacherComplexity H S ≤ 1 := by
  unfold EmpiricalRademacherComplexity
  have h1 : ∑ σ : Fin m → Bool, sSup ((fun g : X → ℝ =>
      (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) '' H) ≤
      ∑ _σ : Fin m → Bool, (1 : ℝ) := by
    apply Finset.sum_le_sum; intro σ _
    apply csSup_le (hne.image _)
    rintro y ⟨p, hp, rfl⟩
    exact inner_le_one S σ p (hH p hp)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  calc 1 / (2 : ℝ) ^ m * _ ≤ 1 / (2 : ℝ) ^ m * (2 ^ m : ℕ) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 := by push_cast; field_simp

end FoundationsML.ModelSelection.RMAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.RMAux in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (m : ℕ) (H H' : Set (X → ℝ)) (hsub : H ⊆ H') (hne : H.Nonempty)
    (hH' : ∀ h ∈ H', ∀ x, h x = 1 ∨ h x = -1)
    (hmeas : Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity H S))
    (hmeas' : Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity H' S)) :
    RademacherComplexity D H m ≤ RademacherComplexity D H' m := by
  have hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1 := fun h hh => hH' h (hsub hh)
  have hne' : H'.Nonempty := hne.mono hsub
  have hint : ∀ G : Set (X → ℝ), G.Nonempty → (∀ h ∈ G, ∀ x, h x = 1 ∨ h x = -1) →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity G S) →
      Integrable (fun S : Fin m → X => EmpiricalRademacherComplexity G S)
        (Measure.pi (fun _ : Fin m => D)) := by
    intro G hG hGv hGm
    refine Integrable.of_bound hGm.aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro S
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [erc_nonneg G hG hGv S], erc_le_one G hG hGv S⟩
  unfold RademacherComplexity
  apply integral_mono (hint H hne hH hmeas) (hint H' hne' hH' hmeas')
  intro S
  unfold EmpiricalRademacherComplexity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum; intro σ _
  exact csSup_le_csSup (bdd_img H' hH' S σ) (hne.image _) (Set.image_mono hsub)
