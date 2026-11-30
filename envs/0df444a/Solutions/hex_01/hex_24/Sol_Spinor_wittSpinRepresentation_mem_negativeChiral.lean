-- Prove2me | solution 1 for Spinor.wittSpinRepresentation_mem_negativeChiral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:37:09.326262+00:00
-- url     : https://prove2.me/submissions/ea2d8afd-1b05-4e14-843f-9ff9c35dcfc5

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_7e.hex_19.Thm_Spinor_spinRepresentation_mem_negativeChiral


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
    {g : spinGroup Q} {x : WittExteriorModel (K := K) Q}
    (hx : x ∈ negativeWittExterior (K := K) Q) :
    wittSpinRepresentation (K := K) Q e g x ∈ negativeWittExterior (K := K) Q := by
  exact HyperbolicPresentation.spinRepresentation_mem_negativeChiral
    (K := K) (Q := Q) (P := wittPresentation (K := K) Q e) (g := g) (x := x) hx
end Spinor
