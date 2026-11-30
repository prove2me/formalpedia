-- Prove2me | solution 1 for Nikodym.Scaffold.D_cons_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:43:37.159242+00:00
-- url     : https://prove2.me/submissions/c9ba0664-30ab-40da-8b81-410336c2a17c

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Theorems.hex_ec.hex_82.Thm_Nikodym_Scaffold_D_succ

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}
namespace Nikodym.Scaffold
theorem _root_.solution (q : ℕ) (Q : Fin k → ℕ) (i : Fin k) :
    D (Fin.cons q Q) i.succ = q * D Q i := by
  rw [D_succ, Fin.cons_zero, Fin.tail_cons]
end Nikodym.Scaffold
