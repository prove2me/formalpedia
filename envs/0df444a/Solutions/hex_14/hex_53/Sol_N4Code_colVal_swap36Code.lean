-- Prove2me | solution 1 for N4Code.colVal_swap36Code
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:41:13.940941+00:00
-- url     : https://prove2.me/submissions/620abffd-f05d-411c-8752-5fe1577d28cd

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_43.hex_41.Thm_N4Code_colVal_col3
import Theorems.hex_81.hex_6e.Thm_N4Code_colVal_col6


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) (u : Fin n) :
    colVal (swap36Code C u) = swapVal36 (colVal (C u)) := by
  rcases htypes u with h1 | h3 | h5 | h6
  · simp [swap36Code, h1, swapVal36]
  · simp [swap36Code, h3, swapVal36, colVal_col6]
  · simp [swap36Code, h5, swapVal36]
  · simp [swap36Code, h6, swapVal36, colVal_col3]
end N4Code
