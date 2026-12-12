-- Prove2me | solution 1 for ForgottenOrderV2.twoblock_counterexample_series
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:31:12.810901+00:00
-- url     : https://prove2.me/submissions/5c096421-3a09-4f1a-8c74-f45e66d011cb

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (a2_num : Int) :
    (2 * (2 * a2_num) = 4 * a2_num) ∧
    (4 * 1 = 1 * 4) ∧
    (4 * 1 = 4) := by
  refine ⟨by omega, by decide, by decide⟩
