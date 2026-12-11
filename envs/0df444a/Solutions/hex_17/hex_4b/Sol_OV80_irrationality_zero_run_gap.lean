-- Prove2me | solution 1 for OV80.irrationality_zero_run_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:20:43.080319+00:00
-- url     : https://prove2.me/submissions/e52ae1bd-8b9d-4c25-85f7-ef79095637e4

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM
import Theorems.hex_e7.hex_e0.Thm_OV80_v2_lt_self
import Theorems.hex_5f.hex_93.Thm_OV80_v2_two_pow
import Theorems.hex_7d.hex_eb.Thm_OV80_v2_two_pow_sub

open OV80

theorem solution (k m : Nat) (_hk : k ≥ 1) (hm1 : m ≥ 1) (hm2 : m < 2 ^ k) :
    sieveExp m + k + 2 ≤ sieveExp (2 ^ k) := by
  unfold sieveExp
  rw [v2_two_pow k]
  let d := 2 ^ k - m
  have hd_pos : d > 0 := by omega
  have hd_lt : d < 2 ^ k := by omega
  have hm_eq : 2 ^ k - d = m := by omega
  have hvm : v2 m = v2 d := by
    rw [← hm_eq]
    exact v2_two_pow_sub k d hd_pos hd_lt
  have hvd_lt : v2 d < d := v2_lt_self d hd_pos
  rw [hvm]
  omega
