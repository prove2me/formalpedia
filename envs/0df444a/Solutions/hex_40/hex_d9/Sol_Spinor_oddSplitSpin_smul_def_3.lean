-- Prove2me | solution 3 for Spinor.oddSplitSpin_smul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:25:11.023805+00:00
-- url     : https://prove2.me/submissions/18c97cb5-58da-4c70-898c-8f4e7c32c05c

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
theorem solution (W : Submodule K V)
    (g : spinGroup (QuadraticForm.dualProd K W))
    (x : oddExteriorSubmodule (K := K) W) :
    g • x = oddSplitSpinRepresentation (K := K) W g x := by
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
