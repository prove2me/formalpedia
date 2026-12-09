-- Prove2me | solution 1 for YM210.add_mul_p
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:35:33.718151+00:00
-- url     : https://prove2.me/submissions/2217f006-307c-429f-acc5-2283db2fc3be

import Definitions.hex_b1.hex_07.Def_Core_88N8AJ
import Theorems.hex_a3.hex_35.Thm_YM210_add_assoc_p
import Theorems.hex_e7.hex_35.Thm_YM210_add_comm_p

open YM210

theorem solution (a b : Nat) : ∀ c : Nat, (a + b) * c = a * c + b * c
  | 0 => rfl
  | c + 1 =>
    Eq.trans (congrArg (· + (a + b)) (solution a b c))
      (Eq.trans (add_assoc_p (a * c) (b * c) (a + b))
        (Eq.trans
          (congrArg (a * c + ·)
            (Eq.trans (add_assoc_p (b * c) a b).symm
              (Eq.trans (congrArg (· + b) (add_comm_p (b * c) a))
                (add_assoc_p a (b * c) b))))
          (add_assoc_p (a * c) a (b * c + b)).symm))
