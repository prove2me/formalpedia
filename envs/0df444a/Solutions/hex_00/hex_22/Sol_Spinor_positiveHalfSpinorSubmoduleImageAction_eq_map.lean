-- Prove2me | solution 1 for Spinor.positiveHalfSpinorSubmoduleImageAction_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:37:59.023961+00:00
-- url     : https://prove2.me/submissions/e73d9d54-e2a9-420e-9529-8e8a2587648d

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map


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
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (g : MonoidHom.range (spinIsometryRepresentation (Q := Q)))
    (x : spinGroup Q) (hx : spinIsometryRepresentation (Q := Q) x = g)
    (L : Submodule K (positiveHalfSpinorModule (K := K) Q)) :
    positiveHalfSpinorSubmoduleImageAction (K := K) Q hQ hsplit g L =
      L.map (positiveHalfSpinRepresentation (K := K) Q hQ hsplit x) := by
  exact HyperbolicPresentation.positiveChiralSpinIsometryImageSubmoduleAction_eq_map
    (K := K) (Q := Q) (P := splitWittPresentation (K := K) Q hQ hsplit)
    g x hx L
end Spinor
