-- Prove2me | solution 1 for BN.mulVec_vecMulVec_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:31:47.600244+00:00
-- url     : https://prove2.me/submissions/8d505ec4-86fc-40c8-88d1-4464bb7dd7cc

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
namespace BN
theorem _root_.solution (w x : Fin 3 → ℝ) :
    vecMulVec w w *ᵥ x = (w ⬝ᵥ x) • w := by
  simp [vecMulVec_mulVec]
end BN
