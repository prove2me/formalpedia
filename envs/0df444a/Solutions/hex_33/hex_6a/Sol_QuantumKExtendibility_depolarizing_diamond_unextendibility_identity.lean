-- Prove2me | solution 1 for QuantumKExtendibility.depolarizing_diamond_unextendibility_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:33:29.578772+00:00
-- url     : https://prove2.me/submissions/bf07a5ce-fd4d-4f25-af09-8d02ccd45b29

import Mathlib.Tactic

theorem solution (d k P D : Int) :
    (d * (k - 1) * D - P * ((d + 1) * k)) * (d * d - 1) =
      (d + 1) * (d * (d - 1) * (k - 1) * D - k * P * (d * d - 1)) := by ring
