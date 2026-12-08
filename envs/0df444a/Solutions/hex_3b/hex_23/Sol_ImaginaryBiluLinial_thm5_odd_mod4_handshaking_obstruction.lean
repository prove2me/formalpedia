-- Prove2me | solution 1 for ImaginaryBiluLinial.thm5_odd_mod4_handshaking_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T18:31:49.277436+00:00
-- url     : https://prove2.me/submissions/63ccd341-e69a-47cd-bfbe-4944750ae511

import Definitions.hex_84.hex_ee.Def_ImaginaryBiluLinialCore_8HTT8B

open ImaginaryBiluLinial ImaginaryBiluLinial.ZGauss ImaginaryBiluLinial.SkewAlg

theorem solution (k : Int) :
    ((4 * k + 3) * (2 * k + 1)) % 2 = 1 := by
  have hexp : (4 * k + 3) * (2 * k + 1) = 2 * (4 * (k * k) + 5 * k + 1) + 1 := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_one]
    have c1 : (4 * k) * (2 * k) = 8 * (k * k) := by
      rw [Int.mul_assoc, Int.mul_comm k (2 * k), Int.mul_assoc, ← Int.mul_assoc 4 2]; rfl
    have c2 : 3 * (2 * k) = 6 * k := by omega
    omega
  rw [hexp]
  omega
