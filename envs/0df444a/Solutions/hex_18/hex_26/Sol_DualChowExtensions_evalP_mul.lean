-- Prove2me | solution 1 for DualChowExtensions.evalP_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:13:36.404578+00:00
-- url     : https://prove2.me/submissions/aea80ac0-9519-4eb7-b664-f620a4acc589

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP
import Theorems.hex_80.hex_d4.Thm_DualChowExtensions_evalP_add
import Theorems.hex_d3.hex_35.Thm_DualChowExtensions_evalP_scale

open DualChowExtensions

theorem solution (x : Int) (p q : List Int) :
    evalP x (polyMul p q) = evalP x p * evalP x q := by
  induction p with
  | nil =>
    change 0 = 0 * evalP x q
    exact (Int.zero_mul _).symm
  | cons a as ih =>
    change evalP x (polyAdd (polyScale a q) (0 :: polyMul as q))
           = (a + x * evalP x as) * evalP x q
    rw [evalP_add, evalP_scale]
    change a * evalP x q + (0 + x * evalP x (polyMul as q))
           = (a + x * evalP x as) * evalP x q
    rw [ih, Int.add_mul, Int.mul_assoc]
    omega
