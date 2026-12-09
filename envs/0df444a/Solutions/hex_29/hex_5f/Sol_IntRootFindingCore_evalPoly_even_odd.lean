-- Prove2me | solution 1 for IntRootFindingCore.evalPoly_even_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:53:37.547683+00:00
-- url     : https://prove2.me/submissions/ac188245-e8fa-4601-bb18-b766af455ec8

import Definitions.hex_96.hex_ad.Def_IntRootFindingCore_9PVRQA

open IntRootFindingCore

theorem solution (p : List Int) (x : Int) :
    evalPoly p x = evalPoly (polyEven p) (x * x) + x * evalPoly (polyOdd p) (x * x) := by
  match p with
  | [] =>
    unfold polyEven polyOdd evalPoly
    simp
  | [a] =>
    change a + x * 0 = (a + (x * x) * 0) + x * 0
    simp
  | a :: b :: rest =>
    have ih := solution rest x
    change a + x * (b + x * evalPoly rest x) =
           (a + (x * x) * evalPoly (polyEven rest) (x * x)) +
           x * (b + (x * x) * evalPoly (polyOdd rest) (x * x))
    rw [ih]
    have h1 : x * (b + x * (evalPoly (polyEven rest) (x * x) + x * evalPoly (polyOdd rest) (x * x))) =
        x * b + (x * x) * evalPoly (polyEven rest) (x * x) +
        x * ((x * x) * evalPoly (polyOdd rest) (x * x)) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add]
      have t1 : x * (x * evalPoly (polyEven rest) (x * x)) = (x * x) * evalPoly (polyEven rest) (x * x) :=
        (Int.mul_assoc x x _).symm
      have t2 : x * (x * (x * evalPoly (polyOdd rest) (x * x))) =
          x * ((x * x) * evalPoly (polyOdd rest) (x * x)) := by
        rw [← Int.mul_assoc x x (evalPoly (polyOdd rest) (x * x))]
      rw [t1, t2]
      omega
    have h2 : x * (b + x * x * evalPoly (polyOdd rest) (x * x)) =
        x * b + x * ((x * x) * evalPoly (polyOdd rest) (x * x)) := Int.mul_add _ _ _
    rw [h1, h2]
    omega
