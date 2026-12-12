-- Prove2me | solution 1 for MMSAuditStability.evalP_norm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:25:12.869273+00:00
-- url     : https://prove2.me/submissions/9237f61a-020d-4a3b-9b40-4a27786ae16e

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem solution (x : Int) (p : List Int) :
    evalP x (polyNorm p) = evalP x p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    unfold polyNorm
    cases hcs : polyNorm cs with
    | nil =>
      rw [hcs] at ih
      have h0 : evalP x cs = 0 := ih.symm
      cases c with
      | ofNat n =>
        cases n with
        | zero => change 0 = 0 + x * evalP x cs; rw [h0, Int.mul_zero]; rfl
        | succ m => change Int.ofNat (m + 1) + x * 0 = Int.ofNat (m + 1) + x * evalP x cs; rw [h0]
      | negSucc m => change Int.negSucc m + x * 0 = Int.negSucc m + x * evalP x cs; rw [h0]
    | cons n ns =>
      rw [hcs] at ih
      change c + x * evalP x (n :: ns) = c + x * evalP x cs
      rw [ih]
