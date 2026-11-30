-- Prove2me | solution 1 for Spinor.finrank_wittExteriorModel_of_hyperbolic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:26:21.983933+00:00
-- url     : https://prove2.me/submissions/409630a9-4097-49fe-a35d-af9a587710fd

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_0f.hex_44.Thm_Spinor_wittIndex_eq_half_finrank_of_hyperbolic
import Theorems.hex_b4.hex_1d.Thm_Spinor_finrank_wittExteriorModel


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
    Module.finrank K (WittExteriorModel (K := K) Q) = 2 ^ (Module.finrank K V / 2) := by
  rw [finrank_wittExteriorModel, wittIndex_eq_half_finrank_of_hyperbolic (K := K) Q e]
end Spinor
