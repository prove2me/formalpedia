-- Prove2me | solution 1 for SubtractionSolitonCore.superlinear_poly_diff_horner
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:55:50.146348+00:00
-- url     : https://prove2.me/submissions/55b5b89d-3081-49be-9fdd-05234a7c72d9

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78
import Theorems.hex_10.hex_91.Thm_SubtractionSolitonCore_evalPoly_add
import Theorems.hex_6f.hex_6e.Thm_SubtractionSolitonCore_evalPoly_mul
import Theorems.hex_3c.hex_52.Thm_SubtractionSolitonCore_evalPoly_scale

open SubtractionSolitonCore

theorem solution (t : Int) :
    2 * (2 * (t + 5) * (t + 5) * (t + 5) - (t + 5) * (t + 5) - 2 * (t + 5) - 2) *
        (2 * (t + 5) * (t + 5) * (t + 5) - (t + 5) * (t + 5) - 2 * (t + 5) - 2) -
    (2 * (t + 5) * (t + 5) - (t + 5) - 1) *
    (2 * (t + 5) * (t + 5) - (t + 5) - 1) *
    (2 * (t + 5) * (t + 5) - (t + 5) - 1) =
    5554 + t * (7224 + t * (3528 + t * (821 + t * (92 + t * 4)))) := by
  have hsq : (t + 5) * (t + 5) = t * t + 10 * t + 25 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have hcb : (t + 5) * (t + 5) * (t + 5) = t * t * t + 15 * (t * t) + 75 * t + 125 := by
    rw [hsq, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have ha : 10 * t * t = 10 * (t * t) := Int.mul_assoc 10 t t
    have hb : 10 * t * 5 = 50 * t := by rw [Int.mul_right_comm]; omega
    have hc : t * t * 5 = 5 * (t * t) := Int.mul_comm (t * t) 5
    rw [ha, hb, hc]; omega
  have hq : 2 * (t + 5) * (t + 5) * (t + 5) - (t + 5) * (t + 5) - 2 * (t + 5) - 2 =
            evalPoly [213, 138, 29, 2] t := by
    have hq1 : 2 * (t + 5) * (t + 5) * (t + 5) - (t + 5) * (t + 5) - 2 * (t + 5) - 2 =
               2 * (t * t * t) + 29 * (t * t) + 138 * t + 213 := by
      rw [Int.mul_assoc 2 (t + 5) (t + 5), Int.mul_assoc 2 ((t + 5) * (t + 5)) (t + 5),
          hcb, hsq, Int.mul_add, Int.mul_add, Int.mul_add, ← Int.mul_assoc 2 15 (t * t)]
      omega
    rw [hq1]
    simp only [evalPoly, Int.mul_zero, Int.add_zero, Int.mul_add]
    have c1 : t * 138 = 138 * t := Int.mul_comm t 138
    have c2 : t * (t * 29) = 29 * (t * t) := by rw [Int.mul_comm t 29, Int.mul_left_comm]
    have c3 : t * (t * (t * 2)) = 2 * (t * t * t) := by
      rw [Int.mul_comm t 2, Int.mul_left_comm t 2 t, Int.mul_left_comm t 2 (t * t), Int.mul_assoc t t t]
    rw [c1, c2, c3]; omega
  have hc : 2 * (t + 5) * (t + 5) - (t + 5) - 1 = evalPoly [44, 19, 2] t := by
    have hc1 : 2 * (t + 5) * (t + 5) - (t + 5) - 1 = 2 * (t * t) + 19 * t + 44 := by
      rw [Int.mul_assoc 2 (t + 5) (t + 5), hsq, Int.mul_add, Int.mul_add]; omega
    rw [hc1]
    simp only [evalPoly, Int.mul_zero, Int.add_zero, Int.mul_add]
    have c1 : t * 19 = 19 * t := Int.mul_comm t 19
    have c2 : t * (t * 2) = 2 * (t * t) := by rw [Int.mul_comm t 2, Int.mul_left_comm]
    rw [c1, c2]; omega
  have hcoeff : polyAdd (polyScale 2 (polyMul [213, 138, 29, 2] [213, 138, 29, 2]))
                        (polyScale (-1) (polyMul (polyMul [44, 19, 2] [44, 19, 2]) [44, 19, 2])) =
                [5554, 7224, 3528, 821, 92, 4, 0] := by decide
  have hdiff : evalPoly (polyAdd (polyScale 2 (polyMul [213, 138, 29, 2] [213, 138, 29, 2]))
                                 (polyScale (-1) (polyMul (polyMul [44, 19, 2] [44, 19, 2]) [44, 19, 2]))) t =
               evalPoly [5554, 7224, 3528, 821, 92, 4, 0] t :=
    congrArg (fun p => evalPoly p t) hcoeff
  have hL : 2 * evalPoly [213, 138, 29, 2] t * evalPoly [213, 138, 29, 2] t -
            evalPoly [44, 19, 2] t * evalPoly [44, 19, 2] t * evalPoly [44, 19, 2] t =
            evalPoly [5554, 7224, 3528, 821, 92, 4, 0] t := by
    rw [← hdiff, evalPoly_add, evalPoly_scale, evalPoly_scale, evalPoly_mul, evalPoly_mul, evalPoly_mul]
    rw [Int.mul_assoc 2 (evalPoly [213, 138, 29, 2] t) (evalPoly [213, 138, 29, 2] t)]
    omega
  rw [hq, hc, hL]
  simp only [evalPoly, Int.mul_zero, Int.add_zero]
