-- Prove2me | solution 1 for Spinor.wittSplitSpinRepresentation_mem_oddWittExterior
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:20:50.698817+00:00
-- url     : https://prove2.me/submissions/c5b032b6-6b67-4dab-9921-9012cba7d3bf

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
variable [FiniteDimensional K V]
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V)
    {g : spinGroup (QuadraticForm.dualProd K Q.wittSubspace)}
    {x : WittExteriorModel (K := K) Q} (hx : x ∈ oddWittExterior (K := K) Q) :
    wittSplitSpinRepresentation (K := K) Q g x ∈ oddWittExterior (K := K) Q := by
  exact splitSpinRepresentation_mem_oddExteriorSubmodule (K := K) (W := Q.wittSubspace) hx
end Spinor
