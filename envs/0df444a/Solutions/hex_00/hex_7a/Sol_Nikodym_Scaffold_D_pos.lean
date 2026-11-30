-- Prove2me | solution 1 for Nikodym.Scaffold.D_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:13:50.736742+00:00
-- url     : https://prove2.me/submissions/80c592c5-2acc-4ce1-b38c-c0d0595403e6

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}
namespace Nikodym.Scaffold
theorem _root_.solution (Q : Fin k → ℕ) (hQ : ∀ i, 1 ≤ Q i) (i : Fin k) : 0 < D Q i :=
  Finset.prod_pos fun j _ ↦ hQ j
end Nikodym.Scaffold
