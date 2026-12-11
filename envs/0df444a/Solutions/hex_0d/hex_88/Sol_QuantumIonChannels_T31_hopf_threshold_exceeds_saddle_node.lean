-- Prove2me | solution 1 for QuantumIonChannels.T31_hopf_threshold_exceeds_saddle_node
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:22:13.960543+00:00
-- url     : https://prove2.me/submissions/68df0ea2-833a-4521-96fd-08ef8a989abc

import Mathlib

theorem solution (lam_n tau_n D : Int) (_htau : tau_n > 0) (hD : D > 0) :
    lam_n * tau_n < lam_n * tau_n + D := by omega
