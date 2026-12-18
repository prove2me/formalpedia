-- Prove2me | solution 1 for ChaosAutobid.theorem_4_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:32:09.187569+00:00
-- url     : https://prove2.me/submissions/2245e128-4d21-4b9c-8a95-31029558b008

import Mathlib
import Definitions.hex_b0.hex_f6.Def_ChaosAutobid_Discrete

namespace ChaosAutobid.E48
open ChaosAutobid MeasureTheory

lemma util (m : ℝ) (hm : 0 ≤ m) :
    unitDensitySystem.utility (fun _ => m) 0 = m - m ^ 2 / 2 := by
  unfold System.utility
  have h0 : unitDensitySystem.inst.utility (fun _ => m) 0 = 0 :=
    Finset.sum_eq_zero (fun j _ => Fin.elim0 j)
  have h1 : ∑ l, (unitDensitySystem.cont l).utility (fun _ => m) 0 =
      ∫ p in Set.Ico 0 m, (1 - p) * 1 := by
    change ∑ l : Fin 1, (unitDensitySystem.cont l).utility (fun _ => m) 0 = _
    rw [Fin.sum_univ_one]
    rfl
  rw [h0, h1, zero_add, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hm]
  simp only [mul_one]
  rw [intervalIntegral.integral_sub (by simp) (by simp)]
  simp

lemma step (r m : ℝ) (hr1 : 1 < r) (hm : 0 ≤ m) (hm2 : m ≤ 2 * r / (r - 1)) :
    unitDensitySystem.gradientStep (r - 1) (fun _ => m) 0 = r * m - (r - 1) * m ^ 2 / 2 := by
  unfold System.gradientStep
  rw [util m hm]
  have hr : 0 < r - 1 := by linarith
  have h1 : (r - 1) * m ≤ 2 * r := by
    rw [le_div_iff₀ hr] at hm2; linarith
  have : 0 ≤ m + (r - 1) * (m - m ^ 2 / 2) := by nlinarith
  rw [max_eq_right this]; ring

end ChaosAutobid.E48

open ChaosAutobid in
theorem solution (r : ℝ) (hr1 : 1 < r) (hr4 : r ≤ 4) :
    (∀ m : ℝ, 0 ≤ m → unitDensitySystem.utility (fun _ => m) 0 = m - m ^ 2 / 2) ∧
    Set.MapsTo (fun m => unitDensitySystem.gradientStep (r - 1) (fun _ => m) 0)
      (Set.Icc 0 (2 * r / (r - 1))) (Set.Icc 0 (2 * r / (r - 1))) ∧
    ∀ m ∈ Set.Icc 0 (2 * r / (r - 1)),
      (r - 1) * unitDensitySystem.gradientStep (r - 1) (fun _ => m) 0 / (2 * r) =
        logistic r ((r - 1) * m / (2 * r)) := by
  have hr : 0 < r - 1 := by linarith
  refine ⟨ChaosAutobid.E48.util, ?_, ?_⟩
  · rintro m ⟨hm0, hm2⟩
    simp only
    rw [ChaosAutobid.E48.step r m hr1 hm0 hm2]
    have h1 : (r - 1) * m ≤ 2 * r := by
      rw [le_div_iff₀ hr] at hm2; linarith
    constructor
    · nlinarith
    · rw [le_div_iff₀ hr]
      nlinarith [sq_nonneg ((r - 1) * m - r)]
  · rintro m ⟨hm0, hm2⟩
    rw [ChaosAutobid.E48.step r m hr1 hm0 hm2]
    unfold logistic
    field_simp
