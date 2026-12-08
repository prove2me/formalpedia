-- Prove2me | solution 3 for BN.fromThreeCols_apply_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:43:17.181325+00:00
-- url     : https://prove2.me/submissions/2cacd64f-433b-4fc0-9dbf-ac20f491c598

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
theorem solution (c0 c1 c2 : Fin 3 → ℝ) (i : Fin 3) :
    fromThreeCols c0 c1 c2 i 1 = c1 i := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold fromThreeCols; first | rfl | simp_all | ring | omega | grind | aesop)
