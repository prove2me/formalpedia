-- Prove2me | solution 3 for BN.elimRes_eq_pivot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:40:35.939775+00:00
-- url     : https://prove2.me/submissions/5462fb29-e9d7-43c5-ac0b-662427690f32

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
theorem solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (j : Fin k) :
    elimRes s t ρ x j (idxZ j) = elimPivot s t ρ x j := by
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
  | (try unfold elimRes; try unfold idxZ; try unfold elimPivot; first | rfl | omega | ring | norm_num | simp_all | grind)
