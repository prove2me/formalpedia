-- Prove2me | solution 1 for N4Code.Equivalent_swap36Code
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:34.121459+00:00
-- url     : https://prove2.me/submissions/28169ab2-96fd-47f2-a1a3-f519f7d9d434

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_23.hex_fb.Thm_N4Code_colVal_col1
import Theorems.hex_9f.hex_43.Thm_N4Code_rowPermute_swap02_col1
import Theorems.hex_a0.hex_af.Thm_N4Code_rowPermute_swap02_col5
import Theorems.hex_88.hex_88.Thm_N4Code_rowPermute_swap02_flip_col3
import Theorems.hex_ea.hex_bd.Thm_N4Code_rowPermute_swap02_flip_col6
import Theorems.hex_43.hex_41.Thm_N4Code_colVal_col3
import Theorems.hex_a7.hex_bd.Thm_N4Code_colVal_col5
import Theorems.hex_81.hex_6e.Thm_N4Code_colVal_col6
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_61.hex_a2.Thm_N4Code_colVal_eq_one_iff_col1
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) :
    Equivalent C (swap36Code C) := by
  refine ⟨swap02, Equiv.refl (Fin n), (fun u => colVal (C u) = 3 ∨ colVal (C u) = 6), ?_⟩
  intro t
  rcases htypes t with h1 | h3 | h5 | h6
  · have hc : C t = col1 := (colVal_eq_one_iff_col1 (C t)).1 h1
    simp [swap36Code, hc, colVal_col1, rowPermute_swap02_col1]
  · have hc : C t = col3 := (colVal_eq_three_iff_col3 (C t)).1 h3
    simp [swap36Code, hc, colVal_col3, rowPermute_swap02_flip_col3]
  · have hc : C t = col5 := (colVal_eq_five_iff_col5 (C t)).1 h5
    simp [swap36Code, hc, colVal_col5, rowPermute_swap02_col5]
  · have hc : C t = col6 := (colVal_eq_six_iff_col6 (C t)).1 h6
    simp [swap36Code, hc, colVal_col6, rowPermute_swap02_flip_col6]
end N4Code
