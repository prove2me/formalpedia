-- Prove2me | solution 1 for CrissCrossDeletion.runs_cons_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:28:25.889264+00:00
-- url     : https://prove2.me/submissions/dd6cd0bd-c77f-4f1a-bcb6-fd55e1dca118

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution (a : Nat) (xs : List Nat) :
    runs xs ≤ runs (a :: xs) ∧ runs (a :: xs) ≤ 1 + runs xs := by
  cases xs with
  | nil => simp [runs]
  | cons b rest =>
    simp only [runs]
    cases Nat.decEq a b with
    | isTrue h => simp [h]
    | isFalse h => simp [h]
