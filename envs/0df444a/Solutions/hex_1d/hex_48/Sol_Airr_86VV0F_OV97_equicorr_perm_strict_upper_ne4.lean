-- Prove2me | solution 1 for Airr_86VV0F.OV97.equicorr_perm_strict_upper_ne4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:47:49.064353+00:00
-- url     : https://prove2.me/submissions/26397011-b5e3-413c-baee-eb1a90c32319

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F
import Theorems.hex_5f.hex_16.Thm_Airr_86VV0F_OV97_denU_pos
import Theorems.hex_e2.hex_5c.Thm_Airr_86VV0F_OV97_equicorr_all_n_upper_envelope
import Theorems.hex_75.hex_bd.Thm_Airr_86VV0F_OV97_int_pow_pos
import Theorems.hex_35.hex_b5.Thm_Airr_86VV0F_OV97_upper_endpoint_comparison

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n : Nat) (hn : 3 ≤ n) (hne : n ≠ 4) :
    8 * ((n : Int) - 1) * scaledI (n : Int) (n - 2) < (4 * (n : Int) - 1) * (n : Int) ^ (n - 2) := by
  by_cases h10 : n ≤ 10
  · match n with
    | 3 => decide | 4 => contradiction | 5 => decide | 6 => decide
    | 7 => decide | 8 => decide | 9 => decide | 10 => decide
  · have henv := equicorr_all_n_upper_envelope (n : Int) (by omega) (n - 2) (by omega)
    have hm : ((n - 2 : Nat) : Int) = (n : Int) - 2 := by omega
    rw [hm] at henv
    have hden : 0 < denU (n : Int) ((n : Int) - 2) := denU_pos (n : Int) ((n : Int) - 2) (by omega) (by omega)
    have hpow : 0 < (n : Int) ^ (n - 2) := int_pow_pos (by omega) (n - 2)
    have hend := upper_endpoint_comparison (n : Int)
    have h1 := Int.mul_le_mul_of_nonneg_left henv (by omega : 0 ≤ 8 * ((n : Int) - 1))
    have h2 : 8 * ((n : Int) - 1) * numU (n : Int) ((n : Int) - 2) <
        (4 * (n : Int) - 1) * denU (n : Int) ((n : Int) - 2) := by omega
    have h3 : (n : Int) ^ (n - 2) * (8 * ((n : Int) - 1) * numU (n : Int) ((n : Int) - 2)) <
        (n : Int) ^ (n - 2) * ((4 * (n : Int) - 1) * denU (n : Int) ((n : Int) - 2)) := by
      have hsub := Int.mul_pos hpow (by omega : 0 < (4 * (n : Int) - 1) * denU (n : Int) ((n : Int) - 2) - 8 * ((n : Int) - 1) * numU (n : Int) ((n : Int) - 2))
      rw [Int.mul_sub] at hsub; omega
    have hl : 8 * ((n : Int) - 1) * (scaledI (n : Int) (n - 2) * denU (n : Int) ((n : Int) - 2)) =
        (8 * ((n : Int) - 1) * scaledI (n : Int) (n - 2)) * denU (n : Int) ((n : Int) - 2) := by ac_rfl
    have hmid : 8 * ((n : Int) - 1) * ((n : Int) ^ (n - 2) * numU (n : Int) ((n : Int) - 2)) =
        (n : Int) ^ (n - 2) * (8 * ((n : Int) - 1) * numU (n : Int) ((n : Int) - 2)) := by ac_rfl
    have hr : (n : Int) ^ (n - 2) * ((4 * (n : Int) - 1) * denU (n : Int) ((n : Int) - 2)) =
        ((4 * (n : Int) - 1) * (n : Int) ^ (n - 2)) * denU (n : Int) ((n : Int) - 2) := by ac_rfl
    rw [hl, hmid] at h1; rw [hr] at h3
    have hcomb := Int.lt_of_le_of_lt h1 h3
    rcases Int.le_total ((4 * (n : Int) - 1) * (n : Int) ^ (n - 2)) (8 * ((n : Int) - 1) * scaledI (n : Int) (n - 2)) with hbad | hok
    · have hpos := Int.mul_le_mul_of_nonneg_right hbad (by omega : 0 ≤ denU (n : Int) ((n : Int) - 2))
      omega
    · have hne_val : 8 * ((n : Int) - 1) * scaledI (n : Int) (n - 2) ≠ (4 * (n : Int) - 1) * (n : Int) ^ (n - 2) := by
        intro heq; rw [heq] at hcomb; omega
      omega
