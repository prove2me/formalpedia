-- Prove2me | solution 1 for BkmEntropicCurvature.thm26_tau_bochner_ratio_invariance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:22:20.936143+00:00
-- url     : https://prove2.me/submissions/ef4f67ae-2a4e-4b78-ad6b-16617b7c4261

import Mathlib

theorem solution (r tau : Int) (hr : r >= 2) (htau : tau > 0) :
    (r * (-1) + r = 0) /\ (r * 1 + r * r = r * (r + 1)) /\ (r * (r + 1) >= 6) /\ (2 * tau > 0) := by
  refine ⟨by ring, by ring, by nlinarith, by omega⟩
