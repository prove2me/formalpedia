-- Prove2me | solution 1 for CrissCrossDeletion.T01_runs_deleteAt_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:28:42.593997+00:00
-- url     : https://prove2.me/submissions/81ce3d05-5b41-4862-ae06-7aee3996642d

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ
import Theorems.hex_0e.hex_c9.Thm_CrissCrossDeletion_runs_cons_bounds

open CrissCrossDeletion

theorem solution (k : Nat) (w : List Nat) : runs (deleteAt k w) ≤ runs w := by
  induction w generalizing k with
  | nil => simp [deleteAt, runs]
  | cons a rest ih =>
    cases k with
    | zero =>
      simp only [deleteAt]
      exact (runs_cons_bounds a rest).1
    | succ j =>
      cases rest with
      | nil => simp [deleteAt, runs]
      | cons b tail =>
        cases j with
        | zero =>
          simp only [deleteAt]
          cases tail with
          | nil => simp [runs]
          | cons c tail2 =>
            simp only [runs]
            cases Nat.decEq a b with
            | isTrue hab =>
              cases Nat.decEq b c with
              | isTrue hbc =>
                have hac : a = c := hab.trans hbc
                simp [hab, hbc]
              | isFalse hbc =>
                simp [hab, hbc]
            | isFalse hab =>
              cases Nat.decEq b c with
              | isTrue hbc =>
                simp [hbc]
              | isFalse hbc =>
                cases Nat.decEq a c with
                | isTrue hac => simp [hbc, hac]; omega
                | isFalse hac => simp [hbc, hac]
        | succ m =>
          have hsub := ih (m + 1)
          simp only [deleteAt] at hsub ⊢
          simp only [runs]
          cases Nat.decEq a b with
          | isTrue hab => simp [hab]; exact hsub
          | isFalse hab => simp [hab]; exact hsub
