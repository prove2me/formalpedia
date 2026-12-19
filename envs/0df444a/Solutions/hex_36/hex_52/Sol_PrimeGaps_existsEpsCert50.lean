-- Prove2me | solution 1 for PrimeGaps.existsEpsCert50
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:30:16.064406+00:00
-- url     : https://prove2.me/submissions/2f99bcb1-969e-47fb-8b94-e164e8c2aef7

import Theorems.hex_95.hex_84.Thm_cert246Data_left_stored_sum
import Theorems.hex_8c.hex_d0.Thm_cert246Data_right_stored_sum
import Theorems.hex_6f.hex_bf.Thm_cert246Data_certificate_from_two_row_sums

theorem solution : PrimeGaps.ExistsEpsCert 50 := by
  exact cert246Data.certificate_from_two_row_sums
    cert246Data.left_stored_sum cert246Data.right_stored_sum
