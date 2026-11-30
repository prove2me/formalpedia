-- Prove2me | solution 1 for P2M_BN___00_6cb26900b0d2
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:22:18.929125+00:00
-- url     : https://prove2.me/submissions/05aa99a7-3325-4514-bd0b-004c7e00a71e

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
theorem _root_.solution : 𝒜 t q 0 0 = a0 t q  := by
  have h00 : 𝒜 t q 0 0 = a0 t q := by
    simp [𝒜, a0, m, v, Matrix.sum_apply, Matrix.vecMulVec_apply]
  exact h00



