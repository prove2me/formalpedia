-- Prove2me | solution 3 for BN.zVec_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:20:40.166044+00:00
-- url     : https://prove2.me/submissions/309e8eee-c94e-4319-be59-32fe979465f8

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
theorem solution (s t : Fin k → ℝ) (i : Fin k) :
    zVec s t i 1 = Real.sqrt (s i) * t i := by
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
  | (try unfold zVec; try unfold Real.sqrt; first | rfl | simp_all | ring | omega | grind | aesop)
