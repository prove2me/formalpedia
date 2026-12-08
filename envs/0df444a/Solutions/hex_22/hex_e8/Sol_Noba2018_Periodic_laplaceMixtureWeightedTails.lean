-- Prove2me | solution 1 for Noba2018.Periodic.laplaceMixtureWeightedTails
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:14:27.613194+00:00
-- url     : https://prove2.me/submissions/b570ad53-adb1-4b99-acd6-2596533da62e

import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Theorems.hex_17.hex_8e.Thm_Noba2018_Periodic_laplaceMixtureDerivative
import Theorems.hex_e9.hex_72.Thm_Noba2018_Periodic_laplaceMixtureCurve

open Noba2018.Periodic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- At every positive lower endpoint, the weighted derivatives are integrable
with any discount tilt strictly above the exponential growth exponent. -/
theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] (A α θ : ℝ) (W : ℝ → ℝ)
    (hθ : α < θ) (hθ' : 0 < θ)
    (hW : ∀ x > 0, W x = A*Real.exp (α*x) - ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ) :
    ∀ n : ℕ, ∀ b > 0, IntegrableOn
      (fun y => Real.exp (-θ*y)*iteratedDeriv n W y) (Ioi b) := by
  obtain ⟨hf,hd⟩ := laplaceMixtureCurve μ A α W hW
  intro n b hb
  let ν := (volume : Measure ℝ).restrict (Ioi b)
  let M (y : ℝ) := ∫ t in Ioi (0 : ℝ), t^n*Real.exp (-y*t) ∂μ
  let d := |A*α^n|
  have he (y : ℝ) : Real.exp (-θ*y)*Real.exp (α*y) = Real.exp (-(θ-α)*y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hM0 (y : ℝ) : 0 ≤ M y := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact mul_nonneg (pow_nonneg (show 0 ≤ t from le_of_lt ht) _) (Real.exp_pos _).le
  have hMle (y : ℝ) (hy : b ≤ y) : M y ≤ M b := by
    refine setIntegral_mono_on (laplaceMixtureDerivative μ n y (hb.trans_le hy)).2
      (laplaceMixtureDerivative μ n b hb).2 measurableSet_Ioi ?_
    intro t ht
    have ht' : 0 < t := ht
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hy) ht'.le)) (pow_nonneg ht'.le _)
  have hC : ContinuousOn (fun y : ℝ => Real.exp (-θ*y)*iteratedDeriv n W y) (Ioi b) :=
    (by fun_prop : Continuous (fun y : ℝ => Real.exp (-θ*y))).continuousOn.mul
      (fun y hy => (hd n y (hb.trans hy)).continuousAt.continuousWithinAt)
  have hdI : IntegrableOn
      (fun y : ℝ => d*Real.exp (-(θ-α)*y) + M b*Real.exp (-θ*y)) (Ioi b) :=
    ((exp_neg_integrableOn_Ioi b (sub_pos.mpr hθ)).const_mul d).add
      ((exp_neg_integrableOn_Ioi b hθ').const_mul (M b))
  apply hdI.mono' (hC.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := b))] with y hy
  have hy' : b < y := hy
  rw [hf n y (hb.trans hy'), norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  change Real.exp (-θ*y)*‖A*α^n*Real.exp (α*y)-(-1)^n*M y‖ ≤ _
  calc
    _ ≤ Real.exp (-θ*y)*(‖A*α^n*Real.exp (α*y)‖+‖(-1)^n*M y‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
    _ = d*Real.exp (-(θ-α)*y) + M y*Real.exp (-θ*y) := by
      have hN1 : ‖A*α^n*Real.exp (α*y)‖ = d*Real.exp (α*y) := by
        rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
        exact rfl
      have hN2 : ‖(-1)^n*M y‖ = M y := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (hM0 y)]
      rw [hN1,hN2,← he]
      ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (hMle y hy'.le) (Real.exp_pos _).le) _

