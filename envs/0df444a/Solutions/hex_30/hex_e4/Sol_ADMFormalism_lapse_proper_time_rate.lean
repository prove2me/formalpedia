-- Prove2me | solution 1 for ADMFormalism.lapse_proper_time_rate
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T21:02:57.284684+00:00
-- url     : https://prove2.me/submissions/ffc2f151-4f8b-4ae8-ad3e-05bde8194dc0

import Mathlib
import Definitions.hex_7a.hex_57.Def_ADMFormalism

set_option autoImplicit false
open ADMFormalism

theorem solution (D : ADMFormalism.ADMData) (t : ℝ) (x : ADMFormalism.Spc3) :
    Real.sqrt (-(ADMFormalism.admForm D t x (1, fun i => -(D.ns t x i))
      (1, fun i => -(D.ns t x i)))) = D.N t x := by
  have h : ADMFormalism.admForm D t x (1, fun i => -(D.ns t x i))
      (1, fun i => -(D.ns t x i)) = -(D.N t x) ^ 2 := by
    simp [ADMFormalism.admForm]
  rw [h, neg_neg, Real.sqrt_sq (D.hN t x).le]
