-- Prove2me | solution 1 for Spinor.hyperbolicCliffordActionOfIsCompl_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:25:25.702896+00:00
-- url     : https://prove2.me/submissions/732d4a1f-3570-49ca-a39d-d0611344b2d3

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
variable {U : Submodule K V}
namespace Spinor
theorem _root_.solution
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W)
    (hsplit : Module.finrank K V = 2 * Module.finrank K W) (hWU : IsCompl W U) :
    Function.Injective
      (hyperbolicCliffordActionOfIsCompl (K := K) (Q := Q) (W := W) (U := U)
        hQ hW hsplit hWU) := by
  exact hyperbolicCliffordAction_injective
    (K := K) (Q := Q) (W := W)
    (e := QuadraticForm.splitIsometryEquivOfIsCompl
      (K := K) (Q := Q) (W := W) (U := U) hQ hW hsplit hWU)
end Spinor
