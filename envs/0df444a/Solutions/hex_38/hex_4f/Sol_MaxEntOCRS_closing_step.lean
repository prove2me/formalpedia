-- Prove2me | solution 1 for MaxEntOCRS.closing_step
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:22:33.200991+00:00
-- url     : https://prove2.me/submissions/a1fe5101-c406-4dba-bb9e-2f3476ebbf74

import Definitions.hex_5e.hex_8e.Def_MaxEntOCRS_alpha
import Definitions.hex_1b.hex_55.Def_MaxEntOCRS_beta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
open MaxEntOCRS

theorem solution (r tN : ℝ) (hr : r < 1 / 2) (htN : tN < 1)
    (h4 : 2 * r * (1 - r) ≤ alpha * (1 - tN))
    (h5 : tN ≤ r * (alpha + beta * tN)) :
    tN ≤ (2 - Real.sqrt 3) / 3 := by
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs2 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 3 := by nlinarith only [hs0, hs2]
  have hslt : Real.sqrt 3 < 2 := by nlinarith only [hs0, hs2]
  have hs3 : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
    calc
      (Real.sqrt 3) ^ 3 = Real.sqrt 3 * (Real.sqrt 3) ^ 2 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hs2]; ring
  let r₀ : ℝ := (3 - Real.sqrt 3) / 6
  let t₀ : ℝ := (2 - Real.sqrt 3) / 3
  have ha : 0 < alpha := by unfold alpha; linarith
  have hb : 0 ≤ beta := by unfold beta alpha; linarith
  have ht₀ : 0 < t₀ := by dsimp [t₀]; linarith
  have hr₀ : r₀ < 1 / 2 := by dsimp [r₀]; linarith
  have hbound : r₀ * beta < 1 := by
    dsimp [r₀, beta, alpha]
    nlinarith only [hs0, hs2]
  have h4eq : 2 * r₀ * (1 - r₀) = alpha * (1 - t₀) := by
    dsimp [r₀, t₀, alpha]
    nlinarith only [hs2]
  have h5eq : t₀ = r₀ * (alpha + beta * t₀) := by
    dsimp [r₀, t₀, beta, alpha]
    nlinarith only [hs2, hs3]
  by_contra hnot
  have ht : t₀ < tN := lt_of_not_ge hnot
  have h4lt : 2 * r * (1 - r) < 2 * r₀ * (1 - r₀) := by
    have hmul := mul_pos ha (sub_pos.mpr ht)
    nlinarith only [h4, h4eq, hmul]
  have hrr : r < r₀ := by
    by_contra h
    have hge : r₀ ≤ r := le_of_not_gt h
    have hpos : 0 ≤ 1 - r - r₀ := by linarith
    have hmul := mul_nonneg (sub_nonneg.mpr hge) hpos
    nlinarith only [h4lt, hmul]
  have htpos : 0 ≤ tN := by linarith
  have hcoef : 0 < alpha + beta * tN :=
    add_pos_of_pos_of_nonneg ha (mul_nonneg hb htpos)
  have hmul := mul_pos (sub_pos.mpr hrr) hcoef
  have hlin : tN < r₀ * (alpha + beta * tN) := by nlinarith only [hmul, h5]
  have hgap := mul_pos (sub_pos.mpr hbound) (sub_pos.mpr ht)
  nlinarith only [hlin, hgap, h5eq]
