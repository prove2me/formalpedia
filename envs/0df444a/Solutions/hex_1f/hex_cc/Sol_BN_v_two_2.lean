-- Prove2me | solution 2 for BN.v_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:07:49.881717+00:00
-- url     : https://prove2.me/submissions/01a6b830-03cd-4157-8c60-81ecb3c96305

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
theorem solution (s : ℝ) : v s 2 = s ^ 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
