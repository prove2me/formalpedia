-- Prove2me | solution 1 for Nikodym.Scaffold.D_le_D
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:51:11.48085+00:00
-- url     : https://prove2.me/submissions/efc1d5a0-e869-458c-94c1-624a3a4b6b8a

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Theorems.hex_b1.hex_52.Thm_Nikodym_Scaffold_D_dvd_D
import Theorems.hex_00.hex_7a.Thm_Nikodym_Scaffold_D_pos

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}
namespace Nikodym.Scaffold
theorem _root_.solution (Q : Fin k → ℕ) (hQ : ∀ i, 1 ≤ Q i) {i j : Fin k} (hij : i ≤ j) :
    D Q i ≤ D Q j :=
  Nat.le_of_dvd (D_pos Q hQ j) (D_dvd_D Q hij)
end Nikodym.Scaffold
