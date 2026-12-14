-- Prove2me | solution 1 for BuenoPerez2026.tau_mul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T03:04:13.171703+00:00
-- url     : https://prove2.me/submissions/248d4307-9d8c-4e84-9b5e-e7ab7ea491ee

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib
open BuenoPerez2026

open Matrix

theorem solution (n : ℕ) : tau n * (n - tau n) = n - 2 := by
  unfold tau
  have h := Real.sq_sqrt (show (0:ℝ) ≤ ((n:ℝ)-2)^2+4 by positivity)
  linear_combination (-1/4 : ℝ) * h


