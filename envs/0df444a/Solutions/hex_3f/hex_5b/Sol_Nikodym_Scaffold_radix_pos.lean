-- Prove2me | solution 1 for Nikodym.Scaffold.radix_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:32:29.61965+00:00
-- url     : https://prove2.me/submissions/7697a768-0bf7-46ab-a545-8a1c15d6ff8b

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Theorems.hex_71.hex_89.Thm_Nikodym_Params_Q_pos


set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {n q k : ℕ}
namespace Nikodym.Scaffold
theorem _root_.solution (hq : 1 ≤ q) (i : Fin k) : 1 ≤ radix n q k i :=
  Params.Q_pos hq _
end Nikodym.Scaffold
