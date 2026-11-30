-- Prove2me | solution 1 for FoundationsML.ModelSelection.optimal_surrogate_risks_vs_bayes_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:27:57.01913+00:00
-- url     : https://prove2.me/submissions/ed5b68f2-0685-4dab-aff2-31851c8e563a

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Theorems.hex_65.hex_e6.Thm_FoundationsML_ModelSelection_bayes_score_optimal

open MeasureTheory FoundationsML.ModelSelection

lemma lkl_negMulLog_le (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : |a * Real.log a| ≤ 1 := by
  rcases eq_or_lt_of_le h0 with ha | ha
  · subst ha; simp
  · have hl : Real.log a ≤ 0 := Real.log_nonpos h0 h1
    have hl2 : 1 - 1 / a ≤ Real.log a := by
      have := Real.one_sub_inv_le_log_of_pos ha; simpa [one_div] using this
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h0 hl)]
    have : a * (1 - 1 / a) ≤ a * Real.log a := mul_le_mul_of_nonneg_left hl2 h0
    have e : a * (1 - 1 / a) = a - 1 := by field_simp
    linarith

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X)
    [IsProbabilityMeasure DX] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    2 * ScoringRisk DX η (BayesScore η) ≤ ∫ x, 4 * η x * (1 - η x) ∂DX ∧
    ∫ x, 4 * η x * (1 - η x) ∂DX ≤
      4 * ScoringRisk DX η (BayesScore η) * (1 - ScoringRisk DX η (BayesScore η)) ∧
    ∫ x, 4 * η x * (1 - η x) ∂DX ≤ ∫ x, 2 * Real.sqrt (η x * (1 - η x)) ∂DX ∧
    2 * ScoringRisk DX η (BayesScore η) ≤
      ∫ x, (-(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x)) ∂DX := by
  rw [(bayes_score_optimal DX η hη_meas hη).1]
  set m : X → ℝ := fun x => min (η x) (1 - η x) with hm
  have hm_meas : Measurable m := by rw [hm]; fun_prop
  have hm01 : ∀ x, 0 ≤ m x ∧ m x ≤ 1 / 2 := by
    intro x; obtain ⟨h0, h1⟩ := hη x
    constructor
    · exact le_min h0 (by linarith)
    · rcases le_total (η x) (1 - η x) with h | h
      · have : m x = η x := min_eq_left h
        rw [this]; linarith
      · have : m x = 1 - η x := min_eq_right h
        rw [this]; linarith
  have hq : ∀ x, η x * (1 - η x) = m x * (1 - m x) := by
    intro x
    rcases le_total (η x) (1 - η x) with h | h
    · have : m x = η x := min_eq_left h
      rw [this]
    · have : m x = 1 - η x := min_eq_right h
      rw [this]; ring
  have bdd : ∀ (f : X → ℝ), Measurable f → (∀ x, |f x| ≤ 4) → Integrable f DX := by
    intro f hf hb
    exact Integrable.of_bound hf.aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have hm_int : Integrable m DX := bdd m hm_meas (fun x => by
    rw [abs_le]; constructor <;> linarith [hm01 x])
  have hm2_int : Integrable (fun x => m x ^ 2) DX := bdd _ (by fun_prop) (fun x => by
    rw [abs_le]; constructor <;> nlinarith [hm01 x])
  have hsq_int : Integrable (fun x => 4 * η x * (1 - η x)) DX := bdd _ (by fun_prop) (fun x => by
    obtain ⟨h0, h1⟩ := hη x
    rw [abs_le]; constructor <;> nlinarith)
  have hsqrt_int : Integrable (fun x => 2 * Real.sqrt (η x * (1 - η x))) DX := bdd _ (by fun_prop)
    (fun x => by
      obtain ⟨h0, h1⟩ := hη x
      have : Real.sqrt (η x * (1 - η x)) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith
      rw [abs_le]; constructor <;> nlinarith [Real.sqrt_nonneg (η x * (1 - η x))])
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hH_int : Integrable
      (fun x => -(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x)) DX := by
    refine bdd _ (by simp only [Real.logb]; fun_prop) (fun x => ?_)
    obtain ⟨h0, h1⟩ := hη x
    have b1 := lkl_negMulLog_le (η x) h0 h1
    have b2 := lkl_negMulLog_le (1 - η x) (by linarith) (by linarith)
    simp only [Real.logb]
    rw [show -(η x * (Real.log (η x) / Real.log 2)) - (1 - η x) * (Real.log (1 - η x) / Real.log 2)
      = -(η x * Real.log (η x) + (1 - η x) * Real.log (1 - η x)) / Real.log 2 by ring,
      abs_div, abs_neg, abs_of_pos (by linarith : (0:ℝ) < Real.log 2),
      div_le_iff₀ (by linarith)]
    have := abs_add_le (η x * Real.log (η x)) ((1 - η x) * Real.log (1 - η x))
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 2m ≤ 4 m (1 - m)
    rw [← integral_const_mul]
    refine integral_mono (hm_int.const_mul 2) hsq_int (fun x => ?_)
    simp only
    rw [mul_assoc, hq x]
    nlinarith [hm01 x]
  · -- ∫ 4 m (1-m) ≤ 4 c (1 - c)
    set c := ∫ x, m x ∂DX with hc
    have e1 : ∫ x, 4 * η x * (1 - η x) ∂DX = 4 * (c - ∫ x, m x ^ 2 ∂DX) := by
      rw [hc, ← integral_sub hm_int hm2_int, ← integral_const_mul]
      congr 1; funext x; rw [mul_assoc, hq x]; ring
    have hvar : 0 ≤ ∫ x, (m x - c) ^ 2 ∂DX := integral_nonneg fun x => sq_nonneg _
    have e2 : ∫ x, (m x - c) ^ 2 ∂DX = ∫ x, m x ^ 2 ∂DX - c ^ 2 := by
      have hlin : (fun x => (m x - c) ^ 2) = fun x => (m x ^ 2 - 2 * c * m x) + c ^ 2 := by
        funext x; ring
      have hA : Integrable (fun x => m x ^ 2 - 2 * c * m x) DX := hm2_int.sub (hm_int.const_mul _)
      rw [hlin, integral_add (f := fun x => m x ^ 2 - 2 * c * m x) (g := fun _ => c ^ 2) hA
          (integrable_const _),
        integral_sub (f := fun x => m x ^ 2) (g := fun x => 2 * c * m x) hm2_int
          (hm_int.const_mul _), integral_const_mul, integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      rw [← hc]; ring
    rw [e1]
    nlinarith
  · refine integral_mono hsq_int hsqrt_int (fun x => ?_)
    obtain ⟨h0, h1⟩ := hη x
    simp only
    set q := η x * (1 - η x) with hqdef
    have hq0 : 0 ≤ q := by rw [hqdef]; nlinarith
    have hq4 : q ≤ 1 / 4 := by rw [hqdef]; nlinarith [sq_nonneg (η x - 1 / 2)]
    have hs := Real.sq_sqrt hq0
    have hs0 := Real.sqrt_nonneg q
    have : Real.sqrt q ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    rw [show 4 * η x * (1 - η x) = 4 * q by rw [hqdef]; ring]
    nlinarith
  · rw [← integral_const_mul]
    refine integral_mono (hm_int.const_mul 2) hH_int (fun x => ?_)
    obtain ⟨h0, h1⟩ := hη x
    simp only
    have hbits : -(η x * Real.logb 2 (η x)) - (1 - η x) * Real.logb 2 (1 - η x) =
        Real.binEntropy (η x) / Real.log 2 := by
      simp only [Real.logb, Real.binEntropy, Real.log_inv]; ring
    rw [hbits, le_div_iff₀ (by linarith)]
    have hsymm : Real.binEntropy (η x) = Real.binEntropy (m x) := by
      rcases le_total (η x) (1 - η x) with h | h
      · rw [show m x = η x from min_eq_left h]
      · rw [show m x = 1 - η x from min_eq_right h, Real.binEntropy_one_sub]
    rw [hsymm]
    obtain ⟨hm0, hm12⟩ := hm01 x
    have hcv := Real.strictConcave_binEntropy.concaveOn.2
      (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
      (show (2⁻¹ : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
      (show 0 ≤ 1 - 2 * m x by linarith) (show 0 ≤ 2 * m x by linarith) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.binEntropy_zero, Real.binEntropy_two_inv] at hcv
    have e : 2 * m x * 2⁻¹ = m x := by ring
    rw [e] at hcv
    linarith
