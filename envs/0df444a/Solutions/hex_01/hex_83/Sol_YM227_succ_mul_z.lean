-- Prove2me | solution 1 for YM227.succ_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:20:45.881709+00:00
-- url     : https://prove2.me/submissions/27c1dcf7-57c1-4af8-b7bc-dcd038551854

import Definitions.hex_9f.hex_d9.Def_Core_851T1K
import Theorems.hex_6c.hex_d9.Thm_YM227_add_assoc_z
import Theorems.hex_fd.hex_9c.Thm_YM227_add_comm_z

open YM227

theorem solution (a : Nat) : ∀ b : Nat, (a + 1) * b = a * b + b
  | 0 => rfl
  | b + 1 => by
    have ih := solution a b
    have h1 : (a + 1) * (b + 1) = (a + 1) * b + (a + 1) := rfl
    have h2 : a * (b + 1) + (b + 1) = (a * b + a) + (b + 1) := rfl
    have h3 : (a * b + b) + (a + 1) = ((a * b + b) + a) + 1 := add_assoc_z (a * b + b) a 1 |>.symm
    have h4 : (a * b + b) + a = (a * b + a) + b :=
      Eq.trans (add_assoc_z (a * b) b a)
        (Eq.trans (congrArg (a * b + ·) (add_comm_z b a)) (add_assoc_z (a * b) a b).symm)
    have h5 : ((a * b + a) + b) + 1 = (a * b + a) + (b + 1) := add_assoc_z (a * b + a) b 1
    exact Eq.trans h1 (Eq.trans (congrArg (· + (a + 1)) ih) (Eq.trans h3 (Eq.trans (congrArg (· + 1) h4) (Eq.trans h5 h2.symm))))
