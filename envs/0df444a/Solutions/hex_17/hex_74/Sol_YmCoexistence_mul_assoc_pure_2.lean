-- Prove2me | solution 2 for YmCoexistence.mul_assoc_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:16:34.150401+00:00
-- url     : https://prove2.me/submissions/567494c0-6174-419f-9ee5-750b6c1c7dc8

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD
import Theorems.hex_ea.hex_e5.Thm_YmCoexistence_mul_add_pure

open YmCoexistence

theorem solution (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a * b) * k + a * b = a * (b * k + b)
    rw [ih, mul_add_pure]
