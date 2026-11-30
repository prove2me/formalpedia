-- Prove2me | solution 1 for Spinor.oddSplitWittCliffordModule_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:30:05.462135+00:00
-- url     : https://prove2.me/submissions/6c5d254b-9962-42b9-a280-5e7b75e94f65

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (a : CliffordAlgebra.even Q) (x : oddWittExterior (K := K) Q) :
    letI := oddSplitWittCliffordModule (K := K) Q hQ hsplit
    a • x = oddSplitWittCliffordAction (K := K) Q hQ hsplit a x := rfl
end Spinor
