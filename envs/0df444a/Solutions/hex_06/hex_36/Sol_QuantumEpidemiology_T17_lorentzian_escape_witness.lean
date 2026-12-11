-- Prove2me | solution 1 for QuantumEpidemiology.T17_lorentzian_escape_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:23:36.033879+00:00
-- url     : https://prove2.me/submissions/d3af3386-711e-404b-a29b-21684a0383da

import Mathlib.Tactic

theorem solution :
    (4 * 0 = 0) ∧
    (4 * 1 = 2 * 1 * (1 + 1)) ∧
    (5 * (4 * 4) = 8 * (2 * 1 * (1 + 4))) := by norm_num
