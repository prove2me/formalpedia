-- Prove2me | solution 1 for P2M_BN___10_31fa46cf0d1f
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:11:36.743644+00:00
-- url     : https://prove2.me/submissions/dfa69c68-e2b0-4469-93a9-617b3a1e860f

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_c1.hex_c9.Thm_P2M_BN___apply_a711fad19abf
attribute [local simp] BN.v_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution : 𝒜 t q 1 0 = -Real.sqrt 2 * m t q 1 := by
  rw [𝒜_apply, if_neg (by decide : (1 : Fin 3) ≠ 0)]
  simp only [v_zero, v_one, mul_one, zero_add, m, pow_one]
  calc
    ∑ r, q r * (-Real.sqrt 2 * t r)
        = ∑ r, -Real.sqrt 2 * (q r * t r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
    _ = -Real.sqrt 2 * ∑ r, q r * t r := (Finset.mul_sum _ _ _).symm
end BN
