-- Prove2me | solution 1 for BN.one_add_mul_sq_eq_sq_mul_max_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:00:15.47313+00:00
-- url     : https://prove2.me/submissions/ca304707-44bf-4113-80d6-e34f5c4b8289

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (1 + s * t) ^ 2 = s ^ 2 * (max (t - (-1 / s)) 0) ^ 2 := by
  have hpos : 0 < t + s⁻¹ := add_pos ht (inv_pos.mpr hs)
  have hmax : max (t - (-1 / s)) 0 = t + s⁻¹ := by
    have : t - (-1 / s) = t + s⁻¹ := by
      rw [neg_div, sub_neg_eq_add, one_div]
    rw [this, max_eq_left hpos.le]
  rw [hmax]
  have hfac : s * (t + s⁻¹) = 1 + s * t := by
    rw [mul_add, mul_inv_cancel₀ hs.ne', add_comm]
  rw [← hfac, mul_pow]
end BN
