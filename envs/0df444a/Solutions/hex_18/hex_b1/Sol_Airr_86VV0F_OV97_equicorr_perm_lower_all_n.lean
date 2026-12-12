-- Prove2me | solution 1 for Airr_86VV0F.OV97.equicorr_perm_lower_all_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:45:45.814453+00:00
-- url     : https://prove2.me/submissions/3aa61706-614d-47c3-9a29-64968f36f860

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F
import Theorems.hex_fb.hex_08.Thm_Airr_86VV0F_OV97_equicorr_all_n_lower_envelope

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n : Nat) (hn : 3 ≤ n) :
    2 * (n : Int) * ((n : Int) - 1) * (n : Int) ^ (n - 2) ≤
      (4 * (n : Int) - 3) * ((n : Int) - 1) * scaledI (n : Int) (n - 2) := by
  have h := equicorr_all_n_lower_envelope (n : Int) (by omega) (n - 2) (by omega)
  have hm : ((n - 2 : Nat) : Int) = (n : Int) - 2 := by omega
  rw [hm] at h
  have hnum : numL (n : Int) ((n : Int) - 2) = 2 * (n : Int) * ((n : Int) - 2) := by
    unfold numL
    have : (n : Int) + ((n : Int) - 2) - 2 = 2 * ((n : Int) - 2) := by omega
    rw [this]; ac_rfl
  have hden : denL (n : Int) ((n : Int) - 2) = (4 * (n : Int) - 3) * ((n : Int) - 2) := by
    unfold denL
    have e2 : (n : Int) + ((n : Int) - 2) - 2 = 2 * ((n : Int) - 2) := by omega
    have e1 : (n : Int) + ((n : Int) - 2) = 2 * ((n : Int) - 1) := by omega
    rw [e2, e1]
    have e3 : 2 * ((n : Int) - 1) * (2 * ((n : Int) - 2)) = (4 * ((n : Int) - 1)) * ((n : Int) - 2) := by
      have : (2 : Int) * 2 = 4 := rfl
      rw [← this]; ac_rfl
    have e4 : (4 * ((n : Int) - 1)) * ((n : Int) - 2) + ((n : Int) - 2) =
        (4 * ((n : Int) - 1) + 1) * ((n : Int) - 2) := by rw [Int.add_mul, Int.one_mul]
    have e5 : 4 * ((n : Int) - 1) + 1 = 4 * (n : Int) - 3 := by omega
    rw [e3, e4, e5]
  rw [hnum, hden] at h
  have hn2 : 0 < (n : Int) - 2 := by omega
  have hcore : 2 * (n : Int) * (n : Int) ^ (n - 2) ≤ (4 * (n : Int) - 3) * scaledI (n : Int) (n - 2) := by
    have hl : (n : Int) ^ (n - 2) * (2 * (n : Int) * ((n : Int) - 2)) =
        (2 * (n : Int) * (n : Int) ^ (n - 2)) * ((n : Int) - 2) := by ac_rfl
    have hr : scaledI (n : Int) (n - 2) * ((4 * (n : Int) - 3) * ((n : Int) - 2)) =
        ((4 * (n : Int) - 3) * scaledI (n : Int) (n - 2)) * ((n : Int) - 2) := by ac_rfl
    rw [hl, hr] at h
    rcases Int.le_total (2 * (n : Int) * (n : Int) ^ (n - 2)) ((4 * (n : Int) - 3) * scaledI (n : Int) (n - 2)) with hok | hbad
    · exact hok
    · have hgt : (4 * (n : Int) - 3) * scaledI (n : Int) (n - 2) = 2 * (n : Int) * (n : Int) ^ (n - 2) ∨
                 (4 * (n : Int) - 3) * scaledI (n : Int) (n - 2) < 2 * (n : Int) * (n : Int) ^ (n - 2) := by omega
      rcases hgt with heq | hlt
      · omega
      · have hpos := Int.mul_pos (by omega : 0 < 2 * (n : Int) * (n : Int) ^ (n - 2) - (4 * (n : Int) - 3) * scaledI (n : Int) (n - 2)) hn2
        rw [Int.sub_mul] at hpos; omega
  have hmul := Int.mul_le_mul_of_nonneg_right hcore (by omega : 0 ≤ (n : Int) - 1)
  have l1 : 2 * (n : Int) * (n : Int) ^ (n - 2) * ((n : Int) - 1) =
      2 * (n : Int) * ((n : Int) - 1) * (n : Int) ^ (n - 2) := by ac_rfl
  have r1 : (4 * (n : Int) - 3) * scaledI (n : Int) (n - 2) * ((n : Int) - 1) =
      (4 * (n : Int) - 3) * ((n : Int) - 1) * scaledI (n : Int) (n - 2) := by ac_rfl
  rw [l1, r1] at hmul; exact hmul
