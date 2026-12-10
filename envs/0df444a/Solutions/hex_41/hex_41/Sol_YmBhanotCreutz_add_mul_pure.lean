-- Prove2me | solution 1 for YmBhanotCreutz.add_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:44:11.990389+00:00
-- url     : https://prove2.me/submissions/86b5fe49-7fd5-4bd4-a08e-c1b0ae266ef6

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC
import Theorems.hex_ce.hex_8b.Thm_YmBhanotCreutz_add_assoc_pure
import Theorems.hex_d7.hex_37.Thm_YmBhanotCreutz_add_comm_pure

open YmBhanotCreutz

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    change (a + b) * k + (a + b) = (a * k + a) + (b * k + b)
    rw [ih]
    rw [add_assoc_pure (a * k) (b * k) (a + b)]
    rw [← add_assoc_pure (b * k) a b]
    rw [add_comm_pure (b * k) a]
    rw [add_assoc_pure a (b * k) b]
    rw [← add_assoc_pure (a * k) a (b * k + b)]
