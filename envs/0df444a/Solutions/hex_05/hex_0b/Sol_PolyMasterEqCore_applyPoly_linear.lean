-- Prove2me | solution 1 for PolyMasterEqCore.applyPoly_linear
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:02:29.244435+00:00
-- url     : https://prove2.me/submissions/518cbe58-e2ac-49c3-aef3-a76fb1e643ec

import Definitions.hex_64.hex_ee.Def_PolyMasterEqCore_9SRBQA

open PolyMasterEqCore

theorem solution (p : List Int) (a b : Int) (E1 E2 : Nat → Int) (t : Nat) :
    applyPoly p (fun n => a * E1 n + b * E2 n) t =
      a * applyPoly p E1 t + b * applyPoly p E2 t := by
  induction p generalizing t with
  | nil => unfold applyPoly; simp
  | cons c ps ih =>
    unfold applyPoly
    rw [ih (t + 1), Int.mul_add, Int.mul_add, Int.mul_add]
    have h1 : c * (a * E1 t) = a * (c * E1 t) := by
      calc c * (a * E1 t) = (c * a) * E1 t := (Int.mul_assoc _ _ _).symm
        _ = (a * c) * E1 t := by rw [Int.mul_comm c a]
        _ = a * (c * E1 t) := Int.mul_assoc _ _ _
    have h2 : c * (b * E2 t) = b * (c * E2 t) := by
      calc c * (b * E2 t) = (c * b) * E2 t := (Int.mul_assoc _ _ _).symm
        _ = (b * c) * E2 t := by rw [Int.mul_comm c b]
        _ = b * (c * E2 t) := Int.mul_assoc _ _ _
    rw [h1, h2]; omega
