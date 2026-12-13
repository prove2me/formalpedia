-- Prove2me | solution 1 for PauliPureTomo.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T21:17:06.136411+00:00
-- url     : https://prove2.me/submissions/f5b0450f-a36b-4bc1-8318-ffa05381c17e

import Mathlib
set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace BoundedSums

private lemma exp_neg_bound {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ -y + 1 + y ^ 2 / 2 := by
  have hq : 0 ≤ -y + 1 + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  calc
    1 ≤ (-y + 1 + y ^ 2 / 2) * (1 + y + y ^ 2 / 2) := by
      nlinarith only [sq_nonneg (y ^ 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hy) hq

private lemma exp_bound {t u B x : ℝ} (ht : 0 ≤ t) (htB : t * B ≤ 1)
    (hu : u = t ∨ u = -t) (hx : x ∈ Set.Icc 0 B) :
    Real.exp (u * x) ≤ (u + t ^ 2 * B / (2 - t * B)) * x + 1 := by
  have hy : 0 ≤ t * x := mul_nonneg ht hx.1
  have hyB : t * x ≤ t * B := mul_le_mul_of_nonneg_left hx.2 ht
  have hd : 0 < 2 - t * x := by linarith
  have hd' : 0 < 2 - t * B := by linarith
  calc
    Real.exp (u * x) ≤ u * x + 1 + (t * x) ^ 2 / (2 - t * x) := by
      rcases hu with rfl | rfl
      · refine (Real.exp_le_two_add_div_two_sub hy (by linarith)).trans_eq ?_
        field_simp
        ring
      · rw [neg_mul]
        refine (exp_neg_bound hy).trans ?_
        exact add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _) hd (by linarith)) _
    _ ≤ u * x + 1 + (t * x) * (t * B) / (2 - t * B) := by
      rw [sq]
      gcongr
      · exact mul_nonneg hy (hy.trans hyB)
    _ = _ := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : ℕ} {X : Fin m → Ω → ℝ} {B : ℝ}

private lemma int_of_bd {Y : Ω → ℝ} (hm : Measurable Y)
    (hb : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (0 : ℝ) B) :
    Integrable Y μ := by
  refine Integrable.of_bound hm.aestronglyMeasurable B ?_
  filter_upwards [hb] with ω hω
  simpa [Real.norm_of_nonneg hω.1] using hω.2

private lemma mgf_single {Y : Ω → ℝ} (hm : Measurable Y)
    (hb : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (0 : ℝ) B)
    {t u : ℝ} (ht : 0 ≤ t) (htB : t * B ≤ 1)
    (hu : u = t ∨ u = -t) :
    mgf Y μ u ≤ Real.exp ((u + t ^ 2 * B / (2 - t * B)) * ∫ ω, Y ω ∂μ) := by
  let a := u + t ^ 2 * B / (2 - t * B)
  have hi := (int_of_bd hm hb).const_mul a
  calc
    mgf Y μ u ≤ ∫ ω, (a * Y ω + 1) ∂μ := by
      refine integral_mono_ae (integrable_exp_mul_of_mem_Icc hm.aemeasurable hb)
        (hi.add (integrable_const (1 : ℝ))) ?_
      filter_upwards [hb] with ω hω using exp_bound ht htB hu hω
    _ = a * (∫ ω, Y ω ∂μ) + 1 := by
      rw [integral_add hi (integrable_const (1 : ℝ)), integral_const_mul]
      simp
    _ ≤ _ := Real.add_one_le_exp _

private lemma mgf_total (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hbd : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) B)
    {t u : ℝ} (ht : 0 ≤ t) (htB : t * B ≤ 1)
    (hu : u = t ∨ u = -t) :
    mgf (∑ i, X i) μ u ≤
      Real.exp ((u + t ^ 2 * B / (2 - t * B)) * ∫ ω, (∑ i, X i) ω ∂μ) := by
  have he : (∫ ω, (∑ i, X i) ω ∂μ) = ∑ i, ∫ ω, X i ω ∂μ := by
    simp_rw [Finset.sum_apply]
    exact integral_finsetSum _ fun i _ => int_of_bd (hX i) (hbd i)
  rw [hind.mgf_sum hX, he, Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => mgf_nonneg)
    fun i _ => mgf_single (hX i) (hbd i) ht htB hu

private lemma error_le {t M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (ht : 0 ≤ t) (htB : t * B ≤ 1) (htM : t * (Real.sqrt (B * M) + B) = 1) :
    t ^ 2 * B / (2 - t * B) * M ≤ 1 / 2 := by
  have he : t ^ 2 * B * M = (1 - t * B) ^ 2 := by
    have h : 1 - t * B = t * Real.sqrt (B * M) := by linarith
    rw [h, mul_pow, Real.sq_sqrt (mul_nonneg hB hM), mul_assoc]
  rw [div_mul_eq_mul_div, he, div_le_iff₀ (by linarith : 0 < 2 - t * B)]
  nlinarith only [mul_nonneg (mul_nonneg ht hB) (sub_nonneg.mpr htB), mul_nonneg ht hB]

private lemma two_tails {S : Ω → ℝ} {t M γ D : ℝ}
    (hi : ∀ u : ℝ, Integrable (fun ω => Real.exp (u * S ω)) μ)
    (hg : 1 ≤ γ) (ht : 0 ≤ t) (htD : t * D = γ)
    (hmgf : ∀ u, u = t ∨ u = -t → mgf S μ u ≤ Real.exp (u * M + 1 / 2)) :
    μ {ω | D < |S ω - M|} ≤ ENNReal.ofReal (2 * Real.exp (-γ / 2)) := by
  have hhi : μ.real {ω | M + D ≤ S ω} ≤ Real.exp (-γ / 2) := by
    refine (measure_ge_le_exp_mul_mgf (M + D) ht (hi t)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hmgf t (.inl rfl)) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have hlo : μ.real {ω | S ω ≤ M - D} ≤ Real.exp (-γ / 2) := by
    refine (measure_le_le_exp_mul_mgf (M - D) (neg_nonpos.mpr ht) (hi (-t))).trans ?_
    refine (mul_le_mul_of_nonneg_left (hmgf (-t) (.inr rfl)) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have hsub : {ω | D < |S ω - M|} ⊆ {ω | M + D ≤ S ω} ∪ {ω | S ω ≤ M - D} := by
    intro ω hw
    change D < |S ω - M| at hw
    rcases lt_abs.mp hw with h | h
    · exact Or.inl (show M + D ≤ S ω by linarith)
    · exact Or.inr (show S ω ≤ M - D by linarith)
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity), two_mul]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hhi hlo))

end BoundedSums

open BoundedSums in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : ℕ} (X : Fin m → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (B : ℝ) (hB : 0 ≤ B) (hbd : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) B) (γ : ℝ) (hγ : 1 ≤ γ) :
    μ {ω | γ * (Real.sqrt (B * ∫ ω', (∑ i, X i ω') ∂μ) + B) <
        |(∑ i, X i ω) - ∫ ω', (∑ i, X i ω') ∂μ|} ≤
      ENNReal.ofReal (2 * Real.exp (-γ / 2)) := by
  let S := ∑ i, X i
  let M := ∫ ω, S ω ∂μ
  have hS : ∀ᵐ ω ∂μ, S ω ∈ Set.Icc (0 : ℝ) (∑ _i : Fin m, B) := by
    filter_upwards [ae_all_iff.mpr hbd] with ω hw
    simp only [S, Finset.sum_apply, Set.mem_Icc]
    exact ⟨Finset.sum_nonneg fun i _ => (hw i).1, Finset.sum_le_sum fun i _ => (hw i).2⟩
  have he : (fun ω => ∑ i, X i ω) = S := by
    funext ω
    exact (Finset.sum_apply ω _ _).symm
  change μ {ω | γ * (Real.sqrt (B * ∫ ω', (∑ i, X i ω') ∂μ) + B) <
      |(fun ω => ∑ i, X i ω) ω - ∫ ω', (∑ i, X i ω') ∂μ|} ≤ _
  rw [he]
  change μ {ω | γ * (Real.sqrt (B * M) + B) < |S ω - M|} ≤ _
  rcases hB.eq_or_lt with h0 | hB'
  · subst B
    have hs0 : S =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [hS] with ω hw
      exact le_antisymm (by simpa using hw.2) hw.1
    have hm0 : M = 0 := by simpa [M] using integral_congr_ae hs0
    refine (measure_mono_ae (t := ∅) ?_).trans (by simp)
    filter_upwards [hs0] with ω hw
    change (γ * (Real.sqrt (0 * M) + 0) < |S ω - M|) → False
    simp [hm0, hw]
  have hM : 0 ≤ M := integral_nonneg_of_ae (hS.mono fun _ hw => hw.1)
  have hpos : 0 < Real.sqrt (B * M) + B := by positivity
  let t := (Real.sqrt (B * M) + B)⁻¹
  have ht : 0 ≤ t := (inv_pos.mpr hpos).le
  have htM : t * (Real.sqrt (B * M) + B) = 1 := inv_mul_cancel₀ hpos.ne'
  have htB : t * B ≤ 1 := by
    rw [← htM]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) ht
  have hmS : Measurable S := by
    simp only [S]
    fun_prop
  apply two_tails (fun _ => integrable_exp_mul_of_mem_Icc hmS.aemeasurable hS) hγ ht
  · rw [mul_left_comm, htM, mul_one]
  intro u hu
  refine (mgf_total hX hind hbd ht htB hu).trans ?_
  rw [Real.exp_le_exp, add_mul]
  exact add_le_add_right (error_le hB hM ht htB htM) _

