-- Prove2me | solution 2 for AddLogReg.Multiclass.result_5
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:12:20.867683+00:00
-- url     : https://prove2.me/submissions/a64f06a9-2127-454a-bde0-bc69c4e062f1

import Definitions.hex_c2.hex_ad.Def_AddLogReg_Multiclass_Setting
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory ENNReal AddLogReg.Multiclass

theorem solution {J : ℕ} [NeZero J] {X : Type*} [MeasurableSpace X]
    (ν : Measure (X × Fin J)) [IsProbabilityMeasure ν]
    (hp : ∀ᵐ x ∂ν.fst, ∀ j, 0 < classProb ν j x ∧ classProb ν j x < 1) :
    (∀ j (g : X → ℝ), Measurable g →
        critOne ν j (fun x => (1 / 2) * Real.log (classProb ν j x / (1 - classProb ν j x))) ≤
          critOne ν j g) ∧
      ∀ G : Fin J → X → ℝ, (∀ j, Measurable (G j)) →
        critMH ν (fun j x => (1 / 2) * Real.log (classProb ν j x / (1 - classProb ν j x))) ≤
          critMH ν G := by
  classical
  let loss (p t : ℝ) := Real.exp (-t) * p + Real.exp t * (1 - p)
  have minimize (p t : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) :
      loss p ((1 / 2) * Real.log (p / (1 - p))) ≤ loss p t := by
    let s := (1 / 2) * Real.log (p / (1 - p))
    change loss p s ≤ loss p t
    have hq := sub_pos.mpr hp₁
    have hs : Real.exp s * Real.exp s * (1 - p) = p := by
      rw [← Real.exp_add, show s + s = Real.log (p / (1 - p)) by dsimp [s]; ring,
        Real.exp_log (div_pos hp₀ hq), div_mul_cancel₀ _ hq.ne']
    have h : 0 ≤ (Real.exp t - Real.exp s) ^ 2 * (1 - p) :=
      mul_nonneg (sq_nonneg _) hq.le
    simp only [loss, Real.exp_neg, inv_mul_eq_div]
    apply (mul_le_mul_iff_of_pos_right (Real.exp_pos t)).mp
    calc
      (p / Real.exp s + Real.exp s * (1 - p)) * Real.exp t =
          2 * Real.exp s * (1 - p) * Real.exp t := by
            rw [show p / Real.exp s = Real.exp s * (1 - p) by
              apply (div_eq_iff (Real.exp_pos s).ne').2
              calc
                p = _ := hs.symm
                _ = _ := by ring]
            ring
      _ ≤ p + Real.exp t ^ 2 * (1 - p) := by linarith only [h, hs]
      _ = (p / Real.exp t + Real.exp t * (1 - p)) * Real.exp t := by
        rw [add_mul, div_mul_cancel₀ _ (Real.exp_pos t).ne']; ring
  have splitLoss (j : Fin J) (g : X → ℝ) (hg : Measurable g) :
      critOne ν j g = ∫⁻ x, ENNReal.ofReal (loss (classProb ν j x) (g x)) ∂ν.fst := by
    have hy : Measurable (fun y : Fin J => ypm y j) := measurable_of_finite _
    unfold critOne
    rw [← Measure.lintegral_condKernel (by fun_prop)]
    apply lintegral_congr
    intro x
    let μ := ν.condKernel x
    let A : Set (Fin J) := {j}
    have hA : MeasurableSet A := measurableSet_singleton _
    have hc : μ.real Aᶜ = 1 - classProb ν j x := probReal_compl_eq_one_sub hA
    change (∫⁻ y, ENNReal.ofReal (Real.exp (-(ypm y j * g x))) ∂μ) = _
    calc
      _ = ∫⁻ y, A.piecewise (fun _ => ENNReal.ofReal (Real.exp (-g x)))
              (fun _ => ENNReal.ofReal (Real.exp (g x))) y ∂μ := by
            apply lintegral_congr
            intro y
            by_cases h : y = j <;> norm_num [A, Set.piecewise, ypm, ystar, h]
      _ = _ := by
        rw [lintegral_piecewise hA, setLIntegral_const, setLIntegral_const]
        change _ = ENNReal.ofReal (Real.exp (-g x) * μ.real A + Real.exp (g x) * (1 - classProb ν j x))
        rw [← hc, ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
          (mul_nonneg (Real.exp_pos _).le measureReal_nonneg),
          ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le,
          ofReal_measureReal, ofReal_measureReal]
  suffices hone : ∀ j (g : X → ℝ), Measurable g →
      critOne ν j (fun x => (1 / 2) * Real.log (classProb ν j x / (1 - classProb ν j x))) ≤
        critOne ν j g from
    ⟨hone, fun G hG => Finset.sum_le_sum fun j _ => hone j (G j) (hG j)⟩
  intro j g hg
  have hj : Measurable (classProb ν j) :=
    (ν.condKernel.measurable_coe (measurableSet_singleton j)).ennreal_toReal
  rw [splitLoss j _ (by fun_prop), splitLoss j g hg]
  apply lintegral_mono_ae
  filter_upwards [hp] with x hx
  exact ENNReal.ofReal_le_ofReal (minimize _ _ (hx j).1 (hx j).2)
