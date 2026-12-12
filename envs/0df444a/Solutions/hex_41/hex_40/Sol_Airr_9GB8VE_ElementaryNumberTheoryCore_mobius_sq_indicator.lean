-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.mobius_sq_indicator
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:02:49.30686+00:00
-- url     : https://prove2.me/submissions/24876211-d25a-4c40-9414-c7244c09c62f

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_84.hex_1a.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sqPart_dvd_iff
import Theorems.hex_a7.hex_e8.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sqPart_eq_one_iff_isSquarefree
import Theorems.hex_7d.hex_ff.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sqPart_pos
import Theorems.hex_2e.hex_20.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum1ToInt_congr
import Theorems.hex_00.hex_74.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum1ToInt_extend_zero
import Theorems.hex_b5.hex_c0.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum_divisors_mobius

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (n : Nat) (hn : 1 ≤ n) :
    sum1ToInt (fun d => if d * d ∣ n then mobius d else 0) n =
    if isSquarefreeBool n then 1 else 0 := by
  have hcongr : sum1ToInt (fun d => if d * d ∣ n then mobius d else 0) n =
      sum1ToInt (fun d => if d ∣ sqPart n then mobius d else 0) n := by
    apply sum1ToInt_congr
    intro d _ _
    simp only [sqPart_dvd_iff n hn d]
  rw [hcongr]
  have hs_pos := sqPart_pos n hn
  have hs_le : sqPart n ≤ n := by
    have hdvd : sqPart n * sqPart n ∣ n := (sqPart_dvd_iff n hn (sqPart n)).mpr (Nat.dvd_refl _)
    have hle1 : sqPart n * sqPart n ≤ n := Nat.le_of_dvd (by omega) hdvd
    have hle2 : sqPart n ≤ sqPart n * sqPart n := Nat.le_mul_self (sqPart n)
    omega
  rw [sum1ToInt_extend_zero hs_le (fun k hk _ => by
    have hnd : ¬(k ∣ sqPart n) := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    simp [hnd])]
  rw [sum_divisors_mobius (sqPart n) hs_pos]
  by_cases hsf : isSquarefreeBool n = true
  · have h1 := (sqPart_eq_one_iff_isSquarefree n hn).mpr hsf
    simp [hsf, h1]
  · have hne : sqPart n ≠ 1 := fun h1 => hsf ((sqPart_eq_one_iff_isSquarefree n hn).mp h1)
    simp [hsf, hne]
