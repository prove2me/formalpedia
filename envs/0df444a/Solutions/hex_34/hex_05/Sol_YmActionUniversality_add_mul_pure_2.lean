-- Prove2me | solution 2 for YmActionUniversality.add_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:49:10.842642+00:00
-- url     : https://prove2.me/submissions/6d8cd3b2-a99e-4821-8cb8-550404187b05

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH
import Theorems.hex_77.hex_8c.Thm_YmActionUniversality_add_assoc_pure
import Theorems.hex_86.hex_52.Thm_YmActionUniversality_add_comm_pure

open YmActionUniversality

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
