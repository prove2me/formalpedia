-- Prove2me | solution 2 for BealCycle20.n7_mod43_and_mod127_all_k_kill
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:37.275945+00:00
-- url     : https://prove2.me/submissions/f41cbfbc-1041-49c2-8891-8e3676d37f84

import Mathlib
import Definitions.hex_84.hex_91.Def_BealCycle20_8648PY

open BealCycle20
theorem solution :
    -- Mod 43 characterization of 14th and 7th powers:
    (allUpTo 43 fun x =>
      let rx := pow14Mod x 43
      rx == 0 || pow3Mod rx 43 == 1) = true ∧
    (allUpTo 43 fun z =>
      let wz := pow7Mod z 43
      wz == 0 || pow6Mod wz 43 == 1) = true ∧
    -- Mod 43 kills j in {1, 2, 3, 4, 6} (inverses of 13^j mod 43 are 10, 14, 11, 24, 35):
    (13 * 10) % 43 = 1 ∧ (13 ^ 2 * 14) % 43 = 1 ∧ (13 ^ 3 * 11) % 43 = 1 ∧
    (13 ^ 4 * 24) % 43 = 1 ∧ (13 ^ 6 * 35) % 43 = 1 ∧
    checkNoSol14Mod43 10 = true ∧
    checkNoSol14Mod43 14 = true ∧
    checkNoSol14Mod43 11 = true ∧
    checkNoSol14Mod43 24 = true ∧
    checkNoSol14Mod43 35 = true ∧
    -- Mod 127 kills j = 5 (13^5 % 127 = 72, inverse 30):
    (allUpTo127 fun x =>
      let rx := pow14Mod x 127
      rx == 0 || pow9Mod rx 127 == 1) = true ∧
    (allUpTo127 fun z =>
      let wz := pow7Mod z 127
      wz == 0 || pow18Mod wz 127 == 1) = true ∧
    (72 * 30) % 127 = 1 ∧
    (13 ^ 5) % 127 = 72 ∧
    (allUpTo127 fun a =>
      if !(a == 0 || pow9Mod a 127 == 1) then true
      else allUpTo127 fun b =>
        if !(b == 0 || pow9Mod b 127 == 1) then true
        else if a == 0 && b == 0 then true
        else
          let w := (((a + b) % 127) * 30) % 127
          w != 0 && pow18Mod w 127 != 1) = true := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
