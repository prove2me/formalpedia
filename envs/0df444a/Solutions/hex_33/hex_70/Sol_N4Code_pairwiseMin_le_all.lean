-- Prove2me | solution 1 for N4Code.pairwiseMin_le_all
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:20.722049+00:00
-- url     : https://prove2.me/submissions/ff015065-2416-4ad5-84b8-f84655974c71

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_77.hex_b1.Thm_N4Code_hammingDist_symm


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) {i j : Fin 4} (hij : i ≠ j) :
    pairwiseMin C ≤ hammingDist (row C i) (row C j) := by
  fin_cases i <;> fin_cases j <;> simp [pairwiseMin, hammingDist_symm] at hij ⊢
end N4Code
