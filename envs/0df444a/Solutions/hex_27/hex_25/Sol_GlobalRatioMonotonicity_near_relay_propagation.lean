-- Prove2me | solution 1 for GlobalRatioMonotonicity.near_relay_propagation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:37:55.232366+00:00
-- url     : https://prove2.me/submissions/5d38a6b2-92a8-4695-a73d-637488447b22

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM
import Theorems.hex_39.hex_94.Thm_GlobalRatioMonotonicity_rat_mul_pos

open GlobalRatioMonotonicity

theorem solution {Q Xmain rho Cmir Crest d1d : Rat}
    (hQ : 19 / 20 < Q)
    (hX : -1 / 20 ≤ Xmain)
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 7 / 200)
    (hCmir : -43 / 50 < Cmir)
    (hCrest : -1 / 100000 < Crest)
    (hd0 : 0 < d1d) (hd1 : d1d < 1 + (1 : Rat) / 1000000000000000) :
    0 < Q + (d1d / (1 - rho)) * Xmain + d1d * Cmir + Crest := by
  have h1mrho_pos : 0 < 1 - rho := by grind
  have hinv_pos : 0 < (1 - rho)⁻¹ := by
    have hne : (1 - rho) ≠ 0 := Rat.ne_of_gt h1mrho_pos
    have h1 : (1 - rho) * (1 - rho)⁻¹ = 1 := Rat.mul_inv_cancel _ hne
    by_cases h : 0 < (1 - rho)⁻¹
    · exact h
    · have hn : 0 ≤ (1 - rho) * (-(1 - rho)⁻¹) := Rat.mul_nonneg (by grind) (by grind)
      grind
  have hinv : (1 - rho)⁻¹ < (200 / 193 : Rat) := by
    have hdiff : 0 < ((1 - rho) - 193 / 200) * (1 - rho)⁻¹ := rat_mul_pos (by grind) hinv_pos
    have hne : (1 - rho) ≠ 0 := Rat.ne_of_gt h1mrho_pos
    have h1 : (1 - rho) * (1 - rho)⁻¹ = 1 := Rat.mul_inv_cancel _ hne
    grind
  have had_pos : 0 < d1d * (1 - rho)⁻¹ := rat_mul_pos hd0 hinv_pos
  have had_ub : d1d * (1 - rho)⁻¹ < (1 + (1 : Rat) / 1000000000000000) * (200 / 193) := by
    have h1 : 0 < d1d * ((200 / 193) - (1 - rho)⁻¹) := rat_mul_pos hd0 (by grind)
    have h2 : 0 < ((1 + (1 : Rat) / 1000000000000000) - d1d) * (200 / 193) :=
      rat_mul_pos (by grind) (by grind)
    grind
  have hterm1 : (d1d / (1 - rho)) * (-1 / 20) ≤ (d1d / (1 - rho)) * Xmain := by
    have heq : d1d / (1 - rho) = d1d * (1 - rho)⁻¹ := rfl
    rw [heq]
    have hdiff : 0 ≤ (d1d * (1 - rho)⁻¹) * (Xmain - (-1 / 20)) :=
      Rat.mul_nonneg (Rat.le_of_lt had_pos) (by grind)
    grind
  have hterm1b : -(1 + (1 : Rat) / 1000000000000000) * (200 / 193) * (1 / 20) <
      (d1d / (1 - rho)) * (-1 / 20) := by
    have heq : d1d / (1 - rho) = d1d * (1 - rho)⁻¹ := rfl
    rw [heq]
    grind
  have hterm2 : -(1 + (1 : Rat) / 1000000000000000) * (43 / 50) < d1d * Cmir := by
    have h1 : 0 < d1d * (Cmir - (-43 / 50)) := rat_mul_pos hd0 (by grind)
    grind
  have _ := hrho0
  grind
