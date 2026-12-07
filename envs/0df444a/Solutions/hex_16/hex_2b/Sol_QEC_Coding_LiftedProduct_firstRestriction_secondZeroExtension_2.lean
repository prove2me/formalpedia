-- Prove2me | solution 2 for QEC.Coding.LiftedProduct.firstRestriction_secondZeroExtension
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:30:02.58899+00:00
-- url     : https://prove2.me/submissions/01e5e851-8cb1-4f8c-bbb9-7c947e513a4f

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
