-- Prove2me | solution 1 for MitoUscDressedThermoCert.resonant_zpe_exact_rational_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:35:36.014169+00:00
-- url     : https://prove2.me/submissions/6695fbf0-f6a7-4376-87fb-41eaa4331586

import Theorems.hex_19.hex_07.Thm_MitoUscDressedThermoCert_int_sq_nonneg

open MitoUscDressedThermoCert

theorem solution (nu_p nu_m w0 : Int)
    (hProd : nu_p * nu_m = w0 * w0) :
    nu_m * (nu_p + nu_m - 2 * w0) = (w0 - nu_m) * (w0 - nu_m) /\
    0 <= nu_m * (nu_p + nu_m - 2 * w0) /\
    (87 - 71 = 16 /\ 16 * 16 = 256 /\ 2 * 128 = 256 /\
     745 * 71 * 1000 < 128 * 413567 /\ 128 * 413567 < 746 * 71 * 1000) := by
  have hId : nu_m * (nu_p + nu_m - 2 * w0) = (w0 - nu_m) * (w0 - nu_m) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_comm nu_m nu_p, hProd]
    have hR : (w0 - nu_m) * (w0 - nu_m) = w0 * w0 - 2 * (nu_m * w0) + nu_m * nu_m := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm w0 nu_m]
      omega
    have h2 : nu_m * (2 * w0) = 2 * (nu_m * w0) := by
      rw [← Int.mul_assoc nu_m 2 w0, Int.mul_comm nu_m 2, Int.mul_assoc 2 nu_m w0]
    rw [hR, h2]
    omega
  exact ⟨hId, by rw [hId]; exact int_sq_nonneg (w0 - nu_m), ⟨rfl, rfl, rfl, by omega, by omega⟩⟩
