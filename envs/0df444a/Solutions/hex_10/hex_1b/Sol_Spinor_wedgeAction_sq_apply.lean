-- Prove2me | solution 1 for Spinor.wedgeAction_sq_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:17:27.039172+00:00
-- url     : https://prove2.me/submissions/cf7550c0-7819-450d-a5fc-3374db6550f4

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
namespace Spinor
theorem _root_.solution (W : Submodule K V) (w : W) (x : IsotropicExteriorModel (K := K) W) :
    wedgeAction (K := K) W w (wedgeAction (K := K) W w x) = 0 := by
  rw [wedgeAction_apply, wedgeAction_apply, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
end Spinor
