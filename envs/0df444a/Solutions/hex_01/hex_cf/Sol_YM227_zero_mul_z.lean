-- Prove2me | solution 1 for YM227.zero_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:19:55.327206+00:00
-- url     : https://prove2.me/submissions/695e334b-f987-40bb-8a90-cc1d7eb197e5

import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227

theorem solution : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => solution a
