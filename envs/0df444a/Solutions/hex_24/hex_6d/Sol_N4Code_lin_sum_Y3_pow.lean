-- Prove2me | solution 1 for N4Code.lin_sum_Y3_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:41:29.512399+00:00
-- url     : https://prove2.me/submissions/6e9f9f03-7356-4c73-bb17-991d9c85eec9

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_0a.hex_68.Thm_N4Code_linAlpha3_zero
import Theorems.hex_37.hex_f1.Thm_N4Code_sum_Icc0_eq_Icc1
import Theorems.hex_47.hex_c5.Thm_N4Code_sum_by_dist


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (t : Fin n) (hcol : C t = col3)
    (hcol' : C' t = col5) (hsame : ∀ u : Fin n, u ≠ t → C' u = C u) (r : ℝ) :
    (∑ y ∈ Finset.univ.filter (linY3 C t), r ^ (dCode C y - 1)) =
      ∑ d ∈ Finset.Icc 1 n, (linAlpha3 C t d : ℝ) * r ^ (d - 1) := by
  have h0 : (linAlpha3 C t 0 : ℝ) = 0 := by
    simp [linAlpha3_zero C C' t hcol hcol' hsame]
  calc
    (∑ y ∈ Finset.univ.filter (linY3 C t), r ^ (dCode C y - 1))
        = ∑ d ∈ Finset.Icc 0 n, (linAlpha3 C t d : ℝ) * r ^ (d - 1) := by
          rw [sum_by_dist C (linY3 C t) (fun d => r ^ (d - 1))]
          simp [linAlpha3]
    _ = ∑ d ∈ Finset.Icc 1 n, (linAlpha3 C t d : ℝ) * r ^ (d - 1) := by
          exact sum_Icc0_eq_Icc1 (fun d => (linAlpha3 C t d : ℝ) * r ^ (d - 1))
            (by simp [h0])
end N4Code
