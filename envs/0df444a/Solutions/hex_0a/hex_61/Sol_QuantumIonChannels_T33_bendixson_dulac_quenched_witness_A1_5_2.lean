-- Prove2me | solution 2 for QuantumIonChannels.T33_bendixson_dulac_quenched_witness_A1_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:22:53.5433+00:00
-- url     : https://prove2.me/submissions/3dac253f-9b08-499a-9eaa-4f3bb3222318

import Mathlib

theorem solution :
    27 * (2 * 2) * (3 * 3 + 3 * 2 + 10 * 10) * (20 * 20)
    < 256 * 3 * ((3 + 2) * (3 + 2) * (3 + 2)) * (9 * 9) := by norm_num
