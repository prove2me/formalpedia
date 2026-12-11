-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T26_simultaneous_enaqt_vmax_and_silencing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:00:24.686931+00:00
-- url     : https://prove2.me/submissions/d6748b8e-a665-4fef-9436-f68361967451

import Mathlib

theorem solution :
    (2 * (1 + 1 + 4) = 12) ∧ (2 * (4 + 2 + 4) = 20) ∧ (2 * 12 > 1 * 20) ∧ (21313 > 21025) := by norm_num
