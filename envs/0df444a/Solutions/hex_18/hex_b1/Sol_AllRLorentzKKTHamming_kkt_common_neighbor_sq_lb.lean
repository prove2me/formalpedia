-- Prove2me | solution 1 for AllRLorentzKKTHamming.kkt_common_neighbor_sq_lb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:44:42.411936+00:00
-- url     : https://prove2.me/submissions/f7c164eb-afee-469e-b51f-abe93e4e417d

import Definitions.hex_e7.hex_09.Def_AllRLorentzKKTHamming_89GTTT
import Theorems.hex_7f.hex_d8.Thm_AllRLorentzKKTHamming_int_mul4
import Theorems.hex_3f.hex_31.Thm_AllRLorentzKKTHamming_int_pow2_eq
import Theorems.hex_ba.hex_fe.Thm_AllRLorentzKKTHamming_int_sq_nonneg
import Theorems.hex_6d.hex_61.Thm_AllRLorentzKKTHamming_int_sub_sq

open AllRLorentzKKTHamming

theorem solution (Phi E0 : Int) :
    Phi ^ 2 ≤ 2 * (Phi ^ 2 - 2 * Phi * E0 + 2 * E0 ^ 2) := by
  have hid : 2 * (Phi ^ 2 - 2 * Phi * E0 + 2 * E0 ^ 2) - Phi ^ 2 = (2 * E0 - Phi) * (2 * E0 - Phi) := by
    rw [int_pow2_eq Phi, int_pow2_eq E0, int_sub_sq]
    have a : (2 * E0) * (2 * E0) = 4 * (E0 * E0) := by rw [int_mul4 2 E0 2 E0]; omega
    have b : 2 * ((2 * E0) * Phi) = 4 * (Phi * E0) := by
      rw [Int.mul_comm (2 * E0) Phi, Int.mul_left_comm Phi 2 E0]; omega
    rw [Int.mul_assoc 2 Phi E0]
    omega
  have hnn : 0 ≤ (2 * E0 - Phi) * (2 * E0 - Phi) := int_sq_nonneg (2 * E0 - Phi)
  omega
