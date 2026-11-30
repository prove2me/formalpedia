-- Prove2me | solution 1 for PeterfalviProblem.SL2.elemY_inv_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:51:26.944654+00:00
-- url     : https://prove2.me/submissions/128b0bd8-b457-43af-84b7-c4942228b50a

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Theorems.hex_bf.hex_1e.Thm_PeterfalviProblem_SL2_elemY_pow_three

set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
open PeterfalviProblem.SL2
variable {F : Type*} [Field F]
variable [CharP F 2]
namespace PeterfalviProblem.SL2
theorem _root_.solution : (elemY (F := F))⁻¹ = elemY ^ 2 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact elemY_pow_three (F := F))
end PeterfalviProblem.SL2
