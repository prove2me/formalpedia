-- Prove2me | solution 1 for BN.v_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:18:42.056806+00:00
-- url     : https://prove2.me/submissions/245a4587-a8e3-4eb6-8dcc-174653045311

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
attribute [local simp] BN.v_zero
attribute [local simp] BN.v_one

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
namespace BN
theorem _root_.solution (s : ℝ) : v s 2 = s ^ 2 := by simp [v]
end BN
