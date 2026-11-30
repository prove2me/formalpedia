-- Prove2me | solution 1 for BN.elimRes_eq_pivot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:56:33.61252+00:00
-- url     : https://prove2.me/submissions/b13c81fe-46ba-4a42-8ced-f66c7ae27a6e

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
import Theorems.hex_66.hex_fe.Thm_BN_elimRes_idxZ

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (j : Fin k) :
    elimRes s t ρ x j (idxZ j) = elimPivot s t ρ x j :=
  elimRes_idxZ s t ρ x j j
end BN
