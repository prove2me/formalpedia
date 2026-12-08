-- Prove2me | solution 3 for BN.Xconfig_eq_mul_transpose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:51.853941+00:00
-- url     : https://prove2.me/submissions/c77889ab-4be0-4db0-8427-6c88031e7bfa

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Xconfig; try unfold configMat; first | rfl | omega | ring | norm_num | simp_all | grind)
