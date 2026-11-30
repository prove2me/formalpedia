-- Prove2me | solution 1 for Nikodym.LowerBound.exists_eq_add_smul_of_lineIdeal_le_pointIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:42:10.707976+00:00
-- url     : https://prove2.me/submissions/fe427f11-827e-447c-a55b-8b56c2c15226

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_22.hex_d6.Thm_Nikodym_LowerBound_lineForm_mem_lineIdeal
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution {v : Fin d → K} (hv : v ≠ 0)
    {x : Fin d → K} (h : lineIdeal b v ≤ pointIdeal x) : ∃ a : K, x = b + a • v := by
  obtain ⟨i, hi⟩ := exists_ne_zero_of_ne_zero hv
  refine ⟨(x i - b i) / v i, funext fun j ↦ ?_⟩
  have hj := mem_pointIdeal.mp (h (lineForm_mem_lineIdeal b v i j))
  simp only [map_sub, map_mul, eval_C, eval_X, sub_eq_zero] at hj
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination hj
end Nikodym.LowerBound
