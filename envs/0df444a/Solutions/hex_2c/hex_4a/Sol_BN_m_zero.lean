-- Prove2me | solution 1 for BN.m_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:09:47.914283+00:00
-- url     : https://prove2.me/submissions/5c365cbd-4afa-442e-bcc6-24b802ced24f

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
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
theorem _root_.solution : m t q 0 = ∑ i, q i := by
  simp [m]
end BN
