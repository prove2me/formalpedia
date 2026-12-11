-- Prove2me | solution 1 for CrissCrossDeletion.T04_delete_adjacent_equal_identical
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:29:32.26697+00:00
-- url     : https://prove2.me/submissions/91dad412-f500-4e88-bc9a-9008c01b8e79

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution (k : Nat) (a : Nat) (pre suf : List Nat)
    (hk : k = pre.length) :
    deleteAt k (pre ++ a :: a :: suf) = deleteAt (k + 1) (pre ++ a :: a :: suf) := by
  subst hk
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, deleteAt]
    exact congrArg (List.cons x) ih
