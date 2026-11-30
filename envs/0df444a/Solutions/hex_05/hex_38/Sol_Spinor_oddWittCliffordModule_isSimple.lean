-- Prove2me | solution 1 for Spinor.oddWittCliffordModule_isSimple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:36:35.869915+00:00
-- url     : https://prove2.me/submissions/15122d75-c150-44d0-be89-0da045db31c8

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_82.hex_5c.Thm_Spinor_HyperbolicPresentation_oddCliffordModule_isSimple

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace))
    (hW : 0 < Module.finrank K Q.wittSubspace) :
    letI := oddWittCliffordModule (K := K) Q e
    IsSimpleModule (CliffordAlgebra.even Q) (oddWittExterior (K := K) Q) := by
  exact HyperbolicPresentation.oddCliffordModule_isSimple
    (K := K) (Q := Q) (P := wittPresentation (K := K) Q e) hW
end Spinor
