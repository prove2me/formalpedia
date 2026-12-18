-- Prove2me | solution 1 for SelectionBiasReg.lemma_5_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:52:05.576472+00:00
-- url     : https://prove2.me/submissions/c0cf7b9e-2059-4ee9-8572-97fbf2278e66

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_a8.hex_b3.Def_SelectionBiasReg_DNV

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

namespace S59

noncomputable abbrev φ : ℝ → ℝ := gaussDensity 1

lemma φ_eq (y : ℝ) : φ y = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/2 : ℝ) * y ^ 2) := by
  simp only [φ, gaussDensity, gaussianPDFReal_def]
  norm_num
  ring_nf
  try simp

lemma φ_neg (y : ℝ) : φ (-y) = φ y := by rw [φ_eq, φ_eq]; ring_nf

lemma φ_pos (y : ℝ) : 0 < φ y := by rw [φ_eq]; positivity

lemma φ_int : MeasureTheory.Integrable φ := by
  have : φ = fun y => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/2 : ℝ) * y ^ 2) := funext φ_eq
  rw [this]; exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul _

lemma yφ_int : MeasureTheory.Integrable (fun y => y * φ y) := by
  have : (fun y => y * φ y) = fun y => (Real.sqrt (2 * Real.pi))⁻¹ * (y * Real.exp (-(1/2 : ℝ) * y ^ 2)) := by
    funext y; rw [φ_eq]; ring
  rw [this]; exact (integrable_mul_exp_neg_mul_sq (by norm_num)).const_mul _

noncomputable def g (y : ℝ) : ℝ := (if 0 < y then (1 : ℝ) else 0) * φ y
noncomputable def k (y : ℝ) : ℝ := y * ((if 0 < y then (1 : ℝ) else 0) * φ y)

lemma g_int : MeasureTheory.Integrable g := by
  refine φ_int.mono' ?_ ?_
  · exact (Measurable.ite measurableSet_Ioi measurable_const measurable_const).aestronglyMeasurable.mul
      φ_int.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y => ?_
    simp only [g, Real.norm_eq_abs]
    split_ifs <;> simp [abs_of_pos (φ_pos y), (φ_pos y).le]

lemma k_int : MeasureTheory.Integrable k := by
  refine yφ_int.norm.mono' ?_ ?_
  · exact measurable_id.aestronglyMeasurable.mul
      ((Measurable.ite measurableSet_Ioi measurable_const measurable_const).aestronglyMeasurable.mul
      φ_int.aestronglyMeasurable)
  · refine Filter.Eventually.of_forall fun y => ?_
    simp only [k, Real.norm_eq_abs]
    split_ifs with h
    · simp [abs_mul]
    · simp; positivity

lemma g_pos : 0 < ∫ y, g y := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun y => by
    simp only [g]; split_ifs <;> simp [(φ_pos y).le]) g_int]
  have : Set.Ioi (0 : ℝ) ⊆ Function.support g := by
    intro y hy; simp only [Function.mem_support, g, if_pos (show (0:ℝ) < y from hy)]
    simpa using (φ_pos y).ne'
  refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono this)
  simp

lemma k_pos : 0 < ∫ y, k y := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun y => by
    simp only [k]; split_ifs with h
    · simp; exact mul_nonneg h.le (φ_pos y).le
    · simp) k_int]
  have : Set.Ioi (0 : ℝ) ⊆ Function.support k := by
    intro y hy; simp only [Function.mem_support, k, if_pos (show (0:ℝ) < y from hy)]
    simpa using ⟨(show (0:ℝ) < y from hy).ne', (φ_pos y).ne'⟩
  refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono this)
  simp

def a0 : TruncX := ⟨0, by simp⟩
def a1 : TruncX := ⟨1, by simp⟩

def S : Set (ℝ × ℝ) := {p | (p.1 = 0 ∧ 0 < p.2) ∨ (p.1 ≠ 0 ∧ p.2 < 0)}

open Classical in
noncomputable def sS : TruncX → ℝ → ℝ :=
  fun (x : TruncX) (y : ℝ) => if ((x : ℝ), y) ∈ S then (1 : ℝ) else 0

noncomputable def μ0 : MeasureTheory.Measure TruncX :=
  (2 : ENNReal)⁻¹ • (MeasureTheory.Measure.dirac a0 + MeasureTheory.Measure.dirac a1)

def f0 : TruncX → ℝ := fun _ => 0

noncomputable def θ0 : Tuple TruncX := ⟨f0, sS, μ0, gaussDensity 1⟩

lemma prop0 : propensity θ0 a0 = ∫ y, g y := by
  simp only [propensity, obsKernel, θ0]
  congr 1; funext y
  simp [g, sS, S, a0, f0, φ]

lemma prop1 : propensity θ0 a1 = ∫ y, g y := by
  rw [← MeasureTheory.integral_neg_eq_self g]
  simp only [propensity, obsKernel, θ0]
  congr 1; funext y
  simp only [g, sS, S, a1, f0, φ_neg, sub_zero]
  simp [φ]

lemma num0 : (∫ y, y * obsKernel θ0.f θ0.s θ0.q a0 y) = ∫ y, k y := by
  simp only [obsKernel, θ0]
  congr 1; funext y
  simp [k, sS, S, a0, f0, φ]

lemma num1 : (∫ y, y * obsKernel θ0.f θ0.s θ0.q a1 y) = -∫ y, k y := by
  rw [← MeasureTheory.integral_neg_eq_self k, ← MeasureTheory.integral_neg]
  simp only [obsKernel, θ0]
  congr 1; funext y
  simp only [k, sS, S, a1, f0, φ_neg, sub_zero]
  simp [φ]
  split_ifs <;> ring

end S59

end SelectionBiasReg


open SelectionBiasReg SelectionBiasReg.S59 in
theorem solution :
    ∃ μ ∈ truncD, ∃ f ∈ truncF, ∃ s ∈ truncS,
      ¬ ∃ lam : ℝ → ℝ, ∀ᵐ x ∂μ,
        selectedMean (⟨f, s, μ, gaussDensity 1⟩ : Tuple TruncX) x =
          f x + lam (propensity (⟨f, s, μ, gaussDensity 1⟩ : Tuple TruncX) x) := by
  refine ⟨μ0, ⟨?_, ?_⟩, f0, ⟨0, fun x => by simp [f0]⟩, sS, ⟨S, ?_, rfl⟩, ?_⟩
  · constructor
    simp [μ0]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  · ext x
    simp only [Set.mem_univ, iff_true]
    rw [MeasureTheory.Measure.mem_support_iff_forall]
    intro U hU
    have hx : x ∈ U := mem_of_mem_nhds hU
    have hx2 : x = a0 ∨ x = a1 := by
      obtain ⟨v, hv⟩ := x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · left; rfl
      · right; rfl
    simp only [μ0, MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.add_apply, smul_eq_mul]
    rcases hx2 with rfl | rfl
    · rw [MeasureTheory.Measure.dirac_apply_of_mem hx]; simp
    · rw [MeasureTheory.Measure.dirac_apply_of_mem hx]; simp
  · intro x
    obtain ⟨v, hv⟩ := x
    rcases hv with rfl | hv
    · refine ⟨⟨1, by simp [S]⟩, ?_⟩
      have : {y : ℝ | ((0 : ℝ), y) ∈ S} = Set.Ioi 0 := by ext y; simp [S]
      simp only at this ⊢; rw [this]; exact isOpen_Ioi
    · simp at hv; subst hv
      refine ⟨⟨-1, by simp [S]⟩, ?_⟩
      have : {y : ℝ | ((1 : ℝ), y) ∈ S} = Set.Iio 0 := by ext y; simp [S]
      simp only at this ⊢; rw [this]; exact isOpen_Iio
  · rintro ⟨lam, hlam⟩
    have hθ : (⟨f0, sS, μ0, gaussDensity 1⟩ : Tuple TruncX) = θ0 := rfl
    rw [hθ] at hlam
    have pt : ∀ a : TruncX, μ0 {a} ≠ 0 → (selectedMean θ0 a = f0 a + lam (propensity θ0 a)) := by
      intro a ha
      by_contra hc
      exact ha (MeasureTheory.measure_mono_null (Set.singleton_subset_iff.2 hc)
        (MeasureTheory.ae_iff.1 hlam))
    have m0 : μ0 {a0} ≠ 0 := by
      simp only [μ0, MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.add_apply,
        MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_singleton a0), smul_eq_mul]
      simp
    have m1 : μ0 {a1} ≠ 0 := by
      simp only [μ0, MeasureTheory.Measure.smul_apply, MeasureTheory.Measure.add_apply,
        MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_singleton a1), smul_eq_mul]
      simp
    have h0 := pt a0 m0
    have h1 := pt a1 m1
    have e0 : selectedMean θ0 a0 = f0 a0 + lam (propensity θ0 a0) := h0
    have e1 : selectedMean θ0 a1 = f0 a1 + lam (propensity θ0 a1) := h1
    simp only [selectedMean, f0, zero_add] at e0 e1
    rw [num0, prop0] at e0
    rw [num1, prop1] at e1
    have hg := g_pos
    have hk := k_pos
    rw [← e0, neg_div] at e1
    have : 0 < (∫ y, k y) / ∫ y, g y := div_pos hk hg
    linarith
