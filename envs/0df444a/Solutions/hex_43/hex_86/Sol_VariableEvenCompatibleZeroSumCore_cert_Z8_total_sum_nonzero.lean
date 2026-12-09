-- Prove2me | solution 1 for VariableEvenCompatibleZeroSumCore.cert_Z8_total_sum_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:35:50.279666+00:00
-- url     : https://prove2.me/submissions/6af52cb6-59bd-4b91-ae43-1e7a4994f97d

import Definitions.hex_b7.hex_a4.Def_VariableEvenCompatibleZeroSumCore_947RB8

open VariableEvenCompatibleZeroSumCore

theorem solution :
    (0 + 1 + 2 + 3 + 4 + 5 + 6 + 7) % 8 = 4 := by
  decide
