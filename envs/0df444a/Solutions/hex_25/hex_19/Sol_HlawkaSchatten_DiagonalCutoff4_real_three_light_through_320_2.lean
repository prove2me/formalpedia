-- Prove2me | solution 2 for HlawkaSchatten.DiagonalCutoff4.real_three_light_through_320
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:37:15.054495+00:00
-- url     : https://prove2.me/submissions/87e46857-5969-45b5-a783-012d251bf544

import Theorems.hex_7e.hex_db.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AllExponents_complex_isLeast
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

private theorem lpNorm_ofReal_local {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    lpNorm p (fun i ↦ (x i : ℂ)) = lpNorm p x := by
  simp [lpNorm]

private theorem real_of_complex_local {p C : ℝ} {n : ℕ}
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin n → ℝ) → ℝ) C := by
  intro x y z
  have h := hC (fun i ↦ (x i : ℂ)) (fun i ↦ (y i : ℂ)) (fun i ↦ (z i : ℂ))
  have hadd (u v : Fin n → ℝ) :
      (fun i ↦ (u i : ℂ)) + (fun i ↦ (v i : ℂ)) =
        fun i ↦ ((u + v) i : ℂ) := by ext; simp
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_ofReal_local] using h

private theorem one_le_threshold_local : (1 : ℝ) ≤ Real.log 3 / Real.log (3 / 2) := by
  have hpos : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  apply (le_div_iff₀ hpos).2
  simpa only [one_mul] using (Real.log_le_log (by norm_num : (0 : ℝ) < 3 / 2)
    (by norm_num : (3 / 2 : ℝ) ≤ 3))

theorem solution :
    ∀ p : ℝ, Real.log 3 / Real.log (3/2) ≤ p → p ≤ (16/5:ℝ) →
      ∀ x y z : Fin 3 → ℝ,
        lpNorm p x + lpNorm p y + lpNorm p z = 1 →
        lpNorm p x ≤ lpNorm p (x+y+z) →
        lpNorm p y ≤ lpNorm p (x+y+z) →
        lpNorm p z ≤ lpNorm p (x+y+z) →
        lpNorm p (x+y+z) < (2*cyclicConstant p-1)^(1-p/(p-1)) →
        0 ≤ hlawkaDeficit p (cyclicConstant p) x y z := by
  intro p hp _ x y z _ _ _ _ _
  have h := real_of_complex_local
    ((HlawkaDiagonal_v1.HlawkaSchatten.AllExponents.complex_isLeast p
      (one_le_threshold_local.trans hp)).1 3) x y z
  dsimp [tripleGap, pairGapSum, pairGap] at h
  dsimp [hlawkaDeficit]
  nlinarith only [h]
