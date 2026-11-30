-- Prove2me | solution 1 for Spinor.wittIndex_eq_half_finrank_of_hyperbolic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:23:42.873618+00:00
-- url     : https://prove2.me/submissions/83506b13-8fff-4b8f-9d64-0cccbea22d7c

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_90.hex_40.Thm_Spinor_finrank_eq_twice_finrank_of_hyperbolic

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    Q.wittIndex = Module.finrank K V / 2 := by
  rw [← Q.finrank_wittSubspace,
    finrank_eq_twice_finrank_of_hyperbolic (K := K) (Q := Q) (W := Q.wittSubspace) e]
  omega
end Spinor
