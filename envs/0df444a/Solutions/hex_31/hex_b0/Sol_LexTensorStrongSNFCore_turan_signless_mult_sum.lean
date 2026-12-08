-- Prove2me | solution 1 for LexTensorStrongSNFCore.turan_signless_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:02:06.643803+00:00
-- url     : https://prove2.me/submissions/6c400a1d-8299-4d80-94de-aae571b73073

import Theorems.hex_4b.hex_b8.Thm_LexTensorStrongSNFCore_turan_lap_mult_sum

open LexTensorStrongSNFCore

theorem solution (a m : Nat) (ha : 3 <= a) (hm : 2 <= m) :
    (a - 1) + 1 + a * (m - 2) + 1 + (a - 2) + 1 = a * m :=
  turan_lap_mult_sum a m (by omega) hm
