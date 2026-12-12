-- Prove2me | solution 1 for BraidLogConcavityCore.strict_lc_of_sync
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:04:14.658875+00:00
-- url     : https://prove2.me/submissions/e06f4b69-186b-4a40-9cd7-6c0210c78268

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN
import Theorems.hex_ad.hex_1a.Thm_BraidLogConcavityCore_lc_sum_decomp

open BraidLogConcavityCore

theorem solution (am a ap bm b bp : Int)
    (hA : am * ap < a ^ 2) (hB : bm * bp ≤ b ^ 2)
    (hS : am * bp + ap * bm ≤ 2 * a * b) :
    (am + bm) * (ap + bp) < (a + b) ^ 2 := by
  have hd := lc_sum_decomp am a ap bm b bp
  omega
