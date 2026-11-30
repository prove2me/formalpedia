-- Prove2me | solution 1 for BN.schurComplementEntry_diag_pos_of_posDef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:23:08.030174+00:00
-- url     : https://prove2.me/submissions/d1ba78ab-e24d-4c22-b34d-85b50b472b89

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
import Theorems.hex_90.hex_0e.Thm_BN_schurComplementEntry_eq_minor_div_det
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix


set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
namespace BN
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {m : ℕ} (e : Fin m → n) (he : e.Injective)
    {α : n} (hα : α ∉ Set.range e) :
    0 < schurComplementEntry A e α α := by
  have hI : (A.submatrix e e).PosDef := hA.submatrix he
  have hdetI : (A.submatrix e e).det ≠ 0 := (PosDef.det_pos hI).ne'
  have heα : (Fin.snoc e α).Injective := Fin.snoc_injective_of_injective he hα
  have hIa : (A.submatrix (Fin.snoc e α) (Fin.snoc e α)).PosDef := hA.submatrix heα
  rw [schurComplementEntry_eq_minor_div_det A e he hα hα hdetI]
  exact div_pos (PosDef.det_pos hIa) (PosDef.det_pos hI)
end BN
