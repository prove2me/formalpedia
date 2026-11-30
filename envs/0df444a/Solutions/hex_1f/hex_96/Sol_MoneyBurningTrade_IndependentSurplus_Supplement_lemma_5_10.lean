-- Prove2me | solution 1 for MoneyBurningTrade.IndependentSurplus.Supplement.lemma_5_10
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T09:04:29.308524+00:00
-- url     : https://prove2.me/submissions/ca69e693-b1f8-479c-8fc2-813c16ff9804

import Mathlib
import Definitions.hex_bd.hex_86.Def_MoneyBurningTrade_IndependentSurplus_Supplement_JointObjectives
import Definitions.hex_d6.hex_55.Def_MoneyBurningTrade_IndependentSurplus_Supplement_GeometricLaw

open MeasureTheory

set_option autoImplicit false
open MoneyBurningTrade.IndependentSurplus.Supplement

theorem solution (n : ℕ) (hn : 4 ≤ n) :
    firstBestSW (geomLaw n) = (n : ℝ) / geomZ n := by
  have hR : 1 ≤ geomRatio n := by
    unfold geomRatio
    rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ n)
  have hRpos : 0 < geomRatio n := by linarith
  have hq : ∀ i, 0 < geomGrid n i := fun i => zpow_pos hRpos _
  have hZ : 0 < geomZ n := by
    unfold geomZ
    apply Finset.sum_pos (fun i _ => by have := hq i; positivity)
    exact ⟨1, by simp; omega⟩
  have hmax : ∀ i ∈ Finset.Icc 1 n, max (geomGrid n (i - 1)) (geomGrid n i) = geomGrid n i := by
    intro i hi
    apply max_eq_right
    unfold geomGrid
    apply zpow_le_zpow_right₀ hR
    have : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    push_cast [this]; omega
  unfold firstBestSW geomLaw
  rw [integral_finsetSum_measure]
  · rw [Finset.sum_congr rfl (fun i hi => by
      rw [integral_smul_measure, integral_dirac, hmax i hi, ENNReal.toReal_ofReal
        (by have := hq i; positivity)])]
    rw [Finset.sum_congr rfl (g := fun _ => 1 / geomZ n) (fun i _ => by
      have := hq i; rw [smul_eq_mul]; field_simp)]
    simp [div_eq_mul_inv]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
