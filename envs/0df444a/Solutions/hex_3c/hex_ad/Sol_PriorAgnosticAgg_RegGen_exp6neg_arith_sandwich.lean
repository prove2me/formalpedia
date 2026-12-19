-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_exp6neg_arith_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:01:02.282535+00:00
-- url     : https://prove2.me/submissions/8a4b5e90-9739-4ba6-bad5-b81660cc3cd9

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_43.hex_2d.Def_PriorAgnosticAgg_SymInst
import Theorems.hex_f8.hex_cf.Thm_PriorAgnosticAgg_RegGen_arith_exp6_sandwich
import Theorems.hex_b0.hex_31.Thm_PriorAgnosticAgg_Reg_relabel_eq

universe u

namespace PriorAgnosticAgg

namespace ExpCor

lemma arith_le_expmean {k : ℝ} (hk : 0 < k) (a b : ℝ) :
    (a + b) / 2 ≤ Real.log ((Real.exp (k * a) + Real.exp (k * b)) / 2) / k := by
  have h := convexOn_exp.2 (Set.mem_univ (k * a)) (Set.mem_univ (k * b))
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have hp : 0 < (Real.exp (k * a) + Real.exp (k * b)) / 2 := by positivity
  have h2 : k * ((a + b) / 2) ≤ Real.log ((Real.exp (k * a) + Real.exp (k * b)) / 2) := by
    rw [Real.le_log_iff_exp_le hp]
    calc Real.exp (k * ((a + b) / 2)) = Real.exp (1 / 2 * (k * a) + 1 / 2 * (k * b)) := by ring_nf
      _ ≤ 1 / 2 * Real.exp (k * a) + 1 / 2 * Real.exp (k * b) := h
      _ = _ := by ring
  rw [le_div_iff₀ hk]; linarith

lemma expmean_mono {k : ℝ} (hk : 0 < k) (hk6 : k ≤ 6) (a b : ℝ) :
    Real.log ((Real.exp (k * a) + Real.exp (k * b)) / 2) / k
      ≤ Real.log ((Real.exp (6 * a) + Real.exp (6 * b)) / 2) / 6 := by
  have hp : 1 ≤ 6 / k := by rw [le_div_iff₀ hk]; linarith
  have h := (convexOn_rpow hp).2 (Set.mem_Ici.2 (Real.exp_pos (k * a)).le)
    (Set.mem_Ici.2 (Real.exp_pos (k * b)).le)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have e1 : Real.exp (k * a) ^ (6 / k) = Real.exp (6 * a) := by
    rw [← Real.exp_mul]; congr 1; field_simp
  have e2 : Real.exp (k * b) ^ (6 / k) = Real.exp (6 * b) := by
    rw [← Real.exp_mul]; congr 1; field_simp
  rw [e1, e2] at h
  have hS : 0 < (Real.exp (k * a) + Real.exp (k * b)) / 2 := by positivity
  have hS6 : 0 < (Real.exp (6 * a) + Real.exp (6 * b)) / 2 := by positivity
  have h' : ((Real.exp (k * a) + Real.exp (k * b)) / 2) ^ (6 / k)
      ≤ (Real.exp (6 * a) + Real.exp (6 * b)) / 2 := by
    calc ((Real.exp (k * a) + Real.exp (k * b)) / 2) ^ (6 / k)
        = (1 / 2 * Real.exp (k * a) + 1 / 2 * Real.exp (k * b)) ^ (6 / k) := by ring_nf
      _ ≤ 1 / 2 * Real.exp (6 * a) + 1 / 2 * Real.exp (6 * b) := h
      _ = _ := by ring
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hS _) h'
  rw [Real.log_rpow hS] at hl
  rw [div_le_div_iff₀ hk (by norm_num)]
  have : 6 / k * Real.log ((Real.exp (k * a) + Real.exp (k * b)) / 2) * k
      = 6 * Real.log ((Real.exp (k * a) + Real.exp (k * b)) / 2) := by field_simp
  nlinarith

lemma measurable_expmean (k : ℝ) :
    Measurable (Function.uncurry fun x₁ x₂ : ℝ =>
      Real.log ((Real.exp (k * x₁) + Real.exp (k * x₂)) / 2) / k) := by
  fun_prop

lemma expmean_neg (k a b : ℝ) (hk : k ≠ 0) :
    1 - Real.log ((Real.exp (k * (1 - a)) + Real.exp (k * (1 - b))) / 2) / k
      = Real.log ((Real.exp (-k * a) + Real.exp (-k * b)) / 2) / (-k) := by
  have h : (Real.exp (k * (1 - a)) + Real.exp (k * (1 - b))) / 2
      = Real.exp k * ((Real.exp (-k * a) + Real.exp (-k * b)) / 2) := by
    rw [mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hp : 0 < (Real.exp (-k * a) + Real.exp (-k * b)) / 2 := by positivity
  rw [h, Real.log_mul (Real.exp_pos k).ne' hp.ne', Real.log_exp]
  field_simp; ring

end ExpCor

/-- **Mirror sandwich**: aggregators between the exponential mean `M_{-6}` and the arithmetic mean
are general-minimax. -/
theorem RegGen_exp6neg_arith_sandwich_aux (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hsand : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      Real.log ((Real.exp (-6 * x₁) + Real.exp (-6 * x₂)) / 2) / (-6) ≤ f x₁ x₂ ∧
        f x₁ x₂ ≤ (x₁ + x₂) / 2) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by
  set g : ℝ → ℝ → ℝ := fun x₁ x₂ => 1 - f (1 - x₁) (1 - x₂) with hg
  have hgm : Measurable (Function.uncurry g) := by
    have : Function.uncurry g = (fun p : ℝ × ℝ => 1 - Function.uncurry f (1 - p.1, 1 - p.2)) := by
      funext p; rfl
    rw [this]
    exact measurable_const.sub (hfm.comp (by fun_prop))
  have hgs : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      (x₁ + x₂) / 2 ≤ g x₁ x₂ ∧ g x₁ x₂ ≤ Real.log ((Real.exp (6 * x₁) + Real.exp (6 * x₂)) / 2) / 6 := by
    intro x₁ h₁ x₂ h₂
    have m₁ : 1 - x₁ ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [h₁.2], by linarith [h₁.1]⟩
    have m₂ : 1 - x₂ ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [h₂.2], by linarith [h₂.1]⟩
    obtain ⟨l, r⟩ := hsand _ m₁ _ m₂
    have e6 := ExpCor.expmean_neg 6 (1 - x₁) (1 - x₂) (by norm_num)
    simp only [sub_sub_cancel] at e6
    simp only [hg]
    constructor <;> linarith
  have h1 := RegGen_arith_exp6_sandwich.{u} g hgm hgs
  have h2 := (Reg_relabel_eq.{u} f (fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial)).2
  unfold RegGen at h1 ⊢
  rw [← h2]
  have : (fun x₁ x₂ => 1 - f (1 - x₁) (1 - x₂)) = g := rfl
  rw [this]; exact h1

/-- **Exponential means `M_k = (1/k) log((e^{k x₁}+e^{k x₂})/2)` are general-minimax for `0 < |k| ≤ 6`.** -/
theorem RegGen_exp_mean_aux (k : ℝ) (hk0 : k ≠ 0) (hk : |k| ≤ 6) :
    RegGen.{u} (fun x₁ x₂ => Real.log ((Real.exp (k * x₁) + Real.exp (k * x₂)) / 2) / k)
      = ((1 / 4 : ℝ) : EReal) := by
  rcases lt_or_gt_of_ne hk0 with hneg | hpos
  · have hk' : -k ≤ 6 := by rw [abs_of_neg hneg] at hk; linarith
    refine RegGen_exp6neg_arith_sandwich_aux.{u} _ (ExpCor.measurable_expmean k) ?_
    intro x₁ _ x₂ _
    have e := ExpCor.expmean_neg (-k) x₁ x₂ (by linarith)
    simp only [neg_neg] at e
    have e6 := ExpCor.expmean_neg 6 x₁ x₂ (by norm_num)
    have m1 := ExpCor.expmean_mono (k := -k) (by linarith) hk' (1 - x₁) (1 - x₂)
    have a1 := ExpCor.arith_le_expmean (k := -k) (by linarith) (1 - x₁) (1 - x₂)
    constructor <;> linarith
  · have hk' : k ≤ 6 := by rw [abs_of_pos hpos] at hk; exact hk
    exact RegGen_arith_exp6_sandwich.{u} _ (ExpCor.measurable_expmean k)
      (fun x₁ _ x₂ _ => ⟨ExpCor.arith_le_expmean hpos x₁ x₂, ExpCor.expmean_mono hpos hk' x₁ x₂⟩)

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hsand : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      Real.log ((Real.exp (-6 * x₁) + Real.exp (-6 * x₂)) / 2) / (-6) ≤ f x₁ x₂ ∧
        f x₁ x₂ ≤ (x₁ + x₂) / 2) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) :=
  RegGen_exp6neg_arith_sandwich_aux.{u} f hfm hsand
