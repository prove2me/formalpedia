-- Prove2me | solution 1 for QuantumKExtendibility.depolarizing_threshold_exact_matching
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:33:52.356645+00:00
-- url     : https://prove2.me/submissions/31f99d1c-a539-4c60-82a2-0757c10a59a8

import Mathlib.Tactic

theorem solution (d k : Int) :
    d * k * (d + 1) - (k - 1) * (d * d - 1) = (d + 1) * (k + d - 1) := by ring
