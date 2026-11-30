-- Prove2me | solution 1 for Spinor.evenWittExterior_isCompl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:17:04.165108+00:00
-- url     : https://prove2.me/submissions/bf2f8b63-5c0d-46a6-a860-79f0e5e48b95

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
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V) :
    IsCompl (evenWittExterior (K := K) Q) (oddWittExterior (K := K) Q) :=
  evenExteriorSubmodule_isCompl (K := K) (W := Q.wittSubspace)
end Spinor
