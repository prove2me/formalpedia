-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_zero_width_below_49
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T17:43:58.510153+00:00
-- url     : https://prove2.me/submissions/2dae0484-be2c-4b72-b665-da1838210dca

import Theorems.hex_d9.hex_fd.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_width
import Theorems.hex_bc.hex_5e.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_width
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    let B := fun v : Fin 4 → ℝ => ∃ a : Fin 3 → ℝ, (∀ j,0≤a j) ∧ (∑ j,a j)≤1 ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        (∑ i,v i*|(![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2] i-h)/2| ^
          (Real.log 3/Real.log 2)) ≤ ∑ j,a j*|x j|^(Real.log 3/Real.log 2)
    ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0≤w 3 → w 3≤1/100 → w 2≤w 1 → w 1≤w 0 →
      w 0≤49/100 → 7/100<w 2+w 3 → B w := by
  intro B w hs he₀ he₁ hw21 hw10 hw0 htail
  have hDen : 0 < 1 - w 3 := by linarith only [he₁]
  by_cases hLargest : 9 / 20 ≤ w 0 / (1 - w 3)
  · have hLo : 2 / 33 ≤ w 2 / (1 - w 3) := by
      rw [le_div_iff₀ hDen]
      linarith only [htail, he₁]
    have hHi : w 0 / (1 - w 3) ≤ 49 / 99 := by
      rw [div_le_iff₀ hDen]
      linarith only [hw0, he₁]
    exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_width w hs he₀ he₁ hw21 hw10 hLargest hLo hHi
  · have hu0 : w 0 / (1 - w 3) < 9 / 20 := lt_of_not_ge hLargest
    have hHi : w 0 / (1 - w 3) ≤ 47 / 100 := by linarith only [hu0]
    have hLo : 1 / 10 ≤ w 2 / (1 - w 3) := by
      have h0 := (div_lt_iff₀ hDen).mp hu0
      rw [Fin.sum_univ_four] at hs
      rw [le_div_iff₀ hDen]
      linarith only [hs, hw10, h0]
    exact HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_width w hs he₀ he₁ hw21 hw10 hLo hHi

#print axioms solution
