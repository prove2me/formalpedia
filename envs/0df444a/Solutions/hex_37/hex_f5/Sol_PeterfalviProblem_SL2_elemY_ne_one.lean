-- Prove2me | solution 1 for PeterfalviProblem.SL2.elemY_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:50:55.170104+00:00
-- url     : https://prove2.me/submissions/b1cffa7a-6609-4a4d-a575-ca46b753ce1a

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply



set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
open PeterfalviProblem.SL2
variable {F : Type*} [Field F]
variable [CharP F 2]
namespace PeterfalviProblem.SL2
theorem _root_.solution : (elemY (F := F)) ≠ 1 := by
  intro h
  have h' : (elemY (F := F) : Matrix (Fin 2) (Fin 2) F) = 1 := by
    rw [h, SpecialLinearGroup.coe_one]
  rw [coe_elemY, Matrix.one_fin_two] at h'
  have h00 := congrFun (congrFun h' 0) 0
  simp at h00
end PeterfalviProblem.SL2
