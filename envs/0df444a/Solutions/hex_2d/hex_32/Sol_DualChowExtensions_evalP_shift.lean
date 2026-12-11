-- Prove2me | solution 1 for DualChowExtensions.evalP_shift
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:13:52.896992+00:00
-- url     : https://prove2.me/submissions/e3ddec3c-76d1-4055-97bc-4bf57e34d44e

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP
import Theorems.hex_80.hex_d4.Thm_DualChowExtensions_evalP_add
import Theorems.hex_18.hex_26.Thm_DualChowExtensions_evalP_mul

open DualChowExtensions

theorem solution (t c : Int) (p : List Int) :
    evalP t (polyShift c p) = evalP (t + c) p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    change evalP t (polyAdd [a] (polyMul [c, 1] (polyShift c as)))
           = a + (t + c) * evalP (t + c) as
    rw [evalP_add, evalP_mul, ih]
    change (a + t * 0) + (c + t * (1 + t * 0)) * evalP (t + c) as
           = a + (t + c) * evalP (t + c) as
    have h1 : a + t * 0 = a := by rw [Int.mul_zero]; omega
    have h2 : c + t * (1 + t * 0) = t + c := by rw [Int.mul_zero, Int.add_zero, Int.mul_one]; omega
    rw [h1, h2]
