-- Prove2me | solution 1 for MMSAuditStability.evalColsSum_cons
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:34:18.360888+00:00
-- url     : https://prove2.me/submissions/f2ef9c24-17ac-4744-a8ec-cc9b9b4dcfef

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem solution (x y aw bw : Int) (dw : Nat) (r : List Int) (rs : BPoly)
    (k m : Nat) (hlen : r.length = k + m) :
    evalColsSum x y aw bw (dw + 1) (r :: rs) k m
    = evalHom x y (r.drop k) * (bw ^ (dw + 1)) + aw * evalColsSum x y aw bw dw rs k m := by
  induction m generalizing k with
  | zero =>
    have hd : r.drop k = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd]
    change 0 = 0 * (bw ^ (dw + 1)) + aw * 0
    rw [Int.zero_mul, Int.mul_zero]; rfl
  | succ s ih =>
    unfold evalColsSum
    have hlt : k < r.length := by omega
    have hcons : r.drop k = r.getD k 0 :: r.drop (k + 1) := by
      have h1 : r.drop k = r[k] :: r.drop (k + 1) := List.drop_eq_getElem_cons hlt
      have h2 : r.getD k 0 = r[k] := by simp [List.getD, List.getElem?_eq_getElem hlt]
      rw [h1, h2]
    have hdlen : (r.drop (k + 1)).length = s := by rw [List.length_drop]; omega
    rw [ih (k + 1) (by omega), hcons]
    change (r.getD k 0 * (bw ^ (dw + 1)) + aw * evalHomSubst aw bw dw (getCol k rs)) * (y ^ s)
           + x * (evalHom x y (r.drop (k + 1)) * (bw ^ (dw + 1)) + aw * evalColsSum x y aw bw dw rs (k + 1) s)
           = (r.getD k 0 * (y ^ (r.drop (k + 1)).length) + x * evalHom x y (r.drop (k + 1))) * (bw ^ (dw + 1))
             + aw * (evalHomSubst aw bw dw (getCol k rs) * (y ^ s) + x * evalColsSum x y aw bw dw rs (k + 1) s)
    rw [hdlen, Int.add_mul, Int.mul_add, Int.add_mul, Int.mul_add]
    have e1 : r.getD k 0 * bw ^ (dw + 1) * y ^ s = r.getD k 0 * y ^ s * bw ^ (dw + 1) := by
      rw [Int.mul_assoc, Int.mul_comm (bw ^ (dw + 1)) (y ^ s), ← Int.mul_assoc]
    have e2 : aw * evalHomSubst aw bw dw (getCol k rs) * y ^ s
            = aw * (evalHomSubst aw bw dw (getCol k rs) * y ^ s) := Int.mul_assoc _ _ _
    have e3 : x * (evalHom x y (r.drop (k + 1)) * bw ^ (dw + 1))
            = x * evalHom x y (r.drop (k + 1)) * bw ^ (dw + 1) := (Int.mul_assoc _ _ _).symm
    have e4 : x * (aw * evalColsSum x y aw bw dw rs (k + 1) s)
            = aw * (x * evalColsSum x y aw bw dw rs (k + 1) s) := Int.mul_left_comm _ _ _
    rw [e1, e2, e3, e4]; omega
