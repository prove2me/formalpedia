-- Prove2me | solution 1 for SchmidtHolonomyMatching.T19_takagi_fallback_imag
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:36:34.052557+00:00
-- url     : https://prove2.me/submissions/84ef4235-2223-4c08-95fd-1eab9d5e6bf3

import Mathlib.Tactic

theorem solution (a v : Int) (hav : a * v = -v) :
    -(a * v) = v := by rw [hav]; ring
