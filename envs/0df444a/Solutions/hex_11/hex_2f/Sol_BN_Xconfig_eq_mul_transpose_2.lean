-- Prove2me | solution 2 for BN.Xconfig_eq_mul_transpose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:56:57.792832+00:00
-- url     : https://prove2.me/submissions/4904c9e2-1c69-4943-bc66-138daedc9ade

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
theorem solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    Xconfig s t ρ x = configMat s t ρ x * (configMat s t ρ x)ᵀ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
