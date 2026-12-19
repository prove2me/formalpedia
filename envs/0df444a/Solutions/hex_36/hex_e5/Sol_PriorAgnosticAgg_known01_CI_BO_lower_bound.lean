-- Prove2me | solution 1 for PriorAgnosticAgg.known01_CI_BO_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:44:33.044809+00:00
-- url     : https://prove2.me/submissions/c4790115-29f0-4fd6-801b-ff55b8edde94

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Theorems.hex_9c.hex_54.Thm_PriorAgnosticAgg_binRegret_le_Reg_CI_BO
universe u

namespace PriorAgnosticAgg

lemma A_ge (f : ℝ → ℝ → ℝ) :
    (Real.sqrt 5 - 2) * (f ((1 + Real.sqrt 5) / 4) ((3 - Real.sqrt 5) / 4) - (3 - Real.sqrt 5) / 4) ^ 2
      ≤ binRegret f 0 1 ((1 + Real.sqrt 5) / 4) 1 1 0 (4 * Real.sqrt 5 - 8) := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  have hr : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 2 < Real.sqrt 5 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3 : Real.sqrt 5 < 3 := by nlinarith
  have e1 : wavg ((1 - (1 + Real.sqrt 5) / 4) * 1) ((1 + Real.sqrt 5) / 4 * 1) 0 1 = (1 + Real.sqrt 5) / 4 := by
    unfold wavg; field_simp; ring
  have e2 : wavg ((1 - (1 + Real.sqrt 5) / 4) * (1 - 0)) ((1 + Real.sqrt 5) / 4 * (1 - (4 * Real.sqrt 5 - 8))) 0 1
      = (3 - Real.sqrt 5) / 4 := by
    unfold wavg; rw [div_eq_iff (by nlinarith)]; linear_combination (-Real.sqrt 5 / 4) * hr
  have e3 : wavg ((1 - (1 + Real.sqrt 5) / 4) * 1 * (1 - 0)) ((1 + Real.sqrt 5) / 4 * 1 * (1 - (4 * Real.sqrt 5 - 8))) 0 1
      = (3 - Real.sqrt 5) / 4 := by
    unfold wavg; rw [div_eq_iff (by nlinarith)]; linear_combination (-Real.sqrt 5 / 4) * hr
  have w : (1 - (1 + Real.sqrt 5) / 4) * 1 * (1 - 0) + (1 + Real.sqrt 5) / 4 * 1 * (1 - (4 * Real.sqrt 5 - 8))
      = Real.sqrt 5 - 2 := by linear_combination (-1) * hr
  rw [e1, e2, e3, w]
  simp only [sub_self, mul_zero, zero_mul, add_zero, zero_add]
  apply le_add_of_nonneg_left
  apply mul_nonneg _ (sq_nonneg _)
  nlinarith

lemma B_ge (f : ℝ → ℝ → ℝ) :
    (Real.sqrt 5 - 2) * (f ((1 + Real.sqrt 5) / 4) ((3 - Real.sqrt 5) / 4) - (1 + Real.sqrt 5) / 4) ^ 2
      ≤ binRegret f 0 1 ((3 - Real.sqrt 5) / 4) (9 - 4 * Real.sqrt 5) 1 1 1 := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  have hr : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 2 < Real.sqrt 5 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3 : Real.sqrt 5 < 3 := by nlinarith
  have e1 : wavg ((1 - (3 - Real.sqrt 5) / 4) * (9 - 4 * Real.sqrt 5)) ((3 - Real.sqrt 5) / 4 * 1) 0 1
      = (1 + Real.sqrt 5) / 4 := by
    unfold wavg; rw [div_eq_iff (by nlinarith)]; linear_combination (Real.sqrt 5 / 4) * hr
  have e2 : wavg ((1 - (3 - Real.sqrt 5) / 4) * 1) ((3 - Real.sqrt 5) / 4 * 1) 0 1 = (3 - Real.sqrt 5) / 4 := by
    unfold wavg; field_simp; ring
  have e3 : wavg ((1 - (3 - Real.sqrt 5) / 4) * (9 - 4 * Real.sqrt 5) * 1) ((3 - Real.sqrt 5) / 4 * 1 * 1) 0 1
      = (1 + Real.sqrt 5) / 4 := by
    unfold wavg; rw [div_eq_iff (by nlinarith)]; linear_combination (Real.sqrt 5 / 4) * hr
  have w : (1 - (3 - Real.sqrt 5) / 4) * (9 - 4 * Real.sqrt 5) * 1 + (3 - Real.sqrt 5) / 4 * 1 * 1
      = Real.sqrt 5 - 2 := by linear_combination (-1) * hr
  rw [e1, e2, e3, w]
  simp only [sub_self, mul_zero, zero_mul, add_zero, zero_add]
  apply le_add_of_nonneg_right
  apply mul_nonneg _ (sq_nonneg _)
  nlinarith

lemma arieli_real (f : ℝ → ℝ → ℝ) :
    (5 * Real.sqrt 5 - 11) / 8 ≤ binRegret f 0 1 ((1 + Real.sqrt 5) / 4) 1 1 0 (4 * Real.sqrt 5 - 8) ∨
    (5 * Real.sqrt 5 - 11) / 8 ≤ binRegret f 0 1 ((3 - Real.sqrt 5) / 4) (9 - 4 * Real.sqrt 5) 1 1 1 := by
  have hA := A_ge f
  have hB := B_ge f
  have hr : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 2 < Real.sqrt 5 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set y := f ((1 + Real.sqrt 5) / 4) ((3 - Real.sqrt 5) / 4)
  by_contra hc
  simp only [not_or, not_le] at hc
  obtain ⟨h1, h2⟩ := hc
  have hw : 0 ≤ Real.sqrt 5 - 2 := by linarith
  have key : (Real.sqrt 5 - 2) * ((y - (3 - Real.sqrt 5) / 4) ^ 2 + (y - (1 + Real.sqrt 5) / 4) ^ 2)
      ≥ 2 * ((5 * Real.sqrt 5 - 11) / 8) := by
    have : (y - (3 - Real.sqrt 5) / 4) ^ 2 + (y - (1 + Real.sqrt 5) / 4) ^ 2
        = (y - 1/2) ^ 2 * 2 + (3 - Real.sqrt 5) / 4 := by linear_combination (1/8) * hr
    rw [this]
    have : (Real.sqrt 5 - 2) * ((3 - Real.sqrt 5) / 4) = 2 * ((5 * Real.sqrt 5 - 11) / 8) := by
      linear_combination (-1/4) * hr
    nlinarith [mul_nonneg hw (sq_nonneg (y - 1/2))]
  nlinarith

theorem known01_CI_BO_lower_bound (f : ℝ → ℝ → ℝ) :
    (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal)
      ≤ Reg.{u} f (fun I => I.IsCI ∧ I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  have hr : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 2 < Real.sqrt 5 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3 : Real.sqrt 5 < 9 / 4 := by nlinarith
  have hθ : IsStatePair 0 1 := by unfold IsStatePair; norm_num
  have mono : Reg.{u} f (fun I => I.IsCI ∧ I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1 ∧ I.TwoSignals)
      ≤ Reg.{u} f (fun I => I.IsCI ∧ I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by
    unfold Reg
    exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u})
      (_ : J.IsCI ∧ J.IsBlackwellOrdered ∧ J.θ₁ = 0 ∧ J.θ₂ = 1) => ((regret f J : ℝ) : EReal)) I
      ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1⟩
  have i01 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have i11 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  rcases arieli_real f with h | h
  · refine le_trans (EReal.coe_le_coe_iff.mpr h) (le_trans ?_ mono)
    exact binRegret_le_Reg_CI_BO f 0 1 hθ _ _ _ _ _ ⟨by linarith, by linarith⟩ i11 i11 i01
      ⟨by linarith, by linarith⟩ (Or.inl rfl)
  · refine le_trans (EReal.coe_le_coe_iff.mpr h) (le_trans ?_ mono)
    exact binRegret_le_Reg_CI_BO f 0 1 hθ _ _ _ _ _ ⟨by linarith, by linarith⟩
      ⟨by nlinarith, by linarith⟩ i11 i11 i11 (Or.inr rfl)

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) :
    (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal)
      ≤ Reg.{u} f (fun I => I.IsCI ∧ I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) :=
  PriorAgnosticAgg.known01_CI_BO_lower_bound f
