-- Prove2me | solution 1 for PeterfalviProblem.sigmaSL2_inr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:32:28.037825+00:00
-- url     : https://prove2.me/submissions/38d152f2-4128-4d84-8b0b-8d977398020b

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example

set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
variable (q : ℕ)
namespace PeterfalviProblem
theorem _root_.solution (hq : q ≠ 0) (u : normOneUnits 2 q) :
    sigmaSL2 q hq (SemidirectProduct.inr u) =
      SL2.torus (sqrtHom q (u : (GaloisField 2 q)ˣ)) :=
  SemidirectProduct.lift_inr _ _ _ _
end PeterfalviProblem
