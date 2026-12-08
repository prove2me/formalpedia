-- Prove2me | solution 3 for QEC.Coding.LiftedProduct.firstRestriction_secondZeroExtension
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:21:07.080787+00:00
-- url     : https://prove2.me/submissions/839c930b-69f6-4343-aca6-57d5199e51c1

import Definitions.hex_b9.hex_a8.Def_QEC_Coding_QLDPC_SourceValidity
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_ad.hex_90.Def_QEC_Coding_ExpanderCodes_LiftedProduct
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.LiftedProduct
universe u v
theorem solution
    {F G aRow aCol bRow bCol : Type*} [Semiring F]
    (D : Data F G aRow aCol bRow bCol) :
    (firstRestriction D).comp (secondZeroExtension D) = 0 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold firstRestriction; try unfold comp; try unfold secondZeroExtension; first | rfl | ring | abel | norm_num | simp_all | grind)
