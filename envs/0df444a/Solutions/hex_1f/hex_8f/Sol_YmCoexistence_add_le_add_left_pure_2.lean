-- Prove2me | solution 2 for YmCoexistence.add_le_add_left_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:17:02.826733+00:00
-- url     : https://prove2.me/submissions/5c4f80da-245b-4703-af9d-e31bf435c10a

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (k : Nat) {a b : Nat} (h : a ≤ b) : k + a ≤ k + b := by
  induction h with
  | refl => exact Nat.le_refl (k + a)
  | @step m _ ih => exact Nat.le_trans ih (Nat.le_succ (k + m))
