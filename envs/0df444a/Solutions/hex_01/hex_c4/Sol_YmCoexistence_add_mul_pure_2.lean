-- Prove2me | solution 2 for YmCoexistence.add_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:16:00.921011+00:00
-- url     : https://prove2.me/submissions/8d0d7abc-2b47-44dc-a4a6-050497048e39

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD
import Theorems.hex_e3.hex_93.Thm_YmCoexistence_add_assoc_pure
import Theorems.hex_6b.hex_ef.Thm_YmCoexistence_add_comm_pure

open YmCoexistence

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
