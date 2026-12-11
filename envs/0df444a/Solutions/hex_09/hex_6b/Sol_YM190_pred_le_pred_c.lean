-- Prove2me | solution 1 for YM190.pred_le_pred_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:52:44.146986+00:00
-- url     : https://prove2.me/submissions/d0561829-94c6-45ad-b1d0-842625d7f788

theorem solution {a b : Nat} (h : a ≤ b) : Nat.pred a ≤ Nat.pred b := by
  induction h with
  | refl => exact Nat.le.refl
  | step h' ih =>
    cases h' with
    | refl =>
      cases a with
      | zero => exact Nat.le.refl
      | succ m => exact Nat.le.step Nat.le.refl
    | step _ => exact Nat.le.step ih
