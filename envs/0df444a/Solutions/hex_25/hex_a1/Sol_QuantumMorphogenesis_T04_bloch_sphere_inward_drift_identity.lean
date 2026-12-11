-- Prove2me | solution 1 for QuantumMorphogenesis.T04_bloch_sphere_inward_drift_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:15:58.883125+00:00
-- url     : https://prove2.me/submissions/1a0d6048-5819-417d-b931-14cdc37cc06d

import Mathlib

theorem solution (z z0 gp gz : Int) :
    -(gz + 2 * gp) * (1 - z * z) - 2 * gz * z * (z - z0) =
    -(2 * gp * (1 - z * z)) - gz * ((z - z0) * (z - z0) + (1 - z0 * z0)) := by ring
