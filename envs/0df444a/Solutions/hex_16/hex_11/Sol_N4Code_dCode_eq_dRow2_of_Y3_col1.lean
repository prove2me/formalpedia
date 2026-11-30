-- Prove2me | solution 1 for N4Code.dCode_eq_dRow2_of_Y3_col1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:38.494993+00:00
-- url     : https://prove2.me/submissions/413e2b85-6c94-4ac4-9e54-594bb1dee0a7

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_c5.hex_cf.Thm_N4Code_Y3_iff_col1
import Theorems.hex_49.hex_a9.Thm_N4Code_dCode_eq_min_dO_dP


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col1) (hy : Y3 C t y) : dCode C y = dRow C 2 y := by
  have h := (Y3_iff_col1 C t y hcol).1 hy
  rcases h with ⟨_hyt, hd3ge, hd2min⟩
  rw [dCode_eq_min_dO_dP C y]
  have hdO : dO C y = dRow C 2 y := by
    change min (dRow C 0 y) (min (dRow C 1 y) (dRow C 3 y)) = dRow C 2 y
    have hminle : min (dRow C 0 y) (dRow C 1 y) ≤ dRow C 3 y := hd3ge
    rw [← min_assoc]
    rw [min_eq_left hminle]
    rw [← hd2min]
  have hdP : dP C y = dRow C 2 y := rfl
  rw [hdO, hdP]
  simp
end N4Code
