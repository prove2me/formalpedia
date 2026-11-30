-- Prove2me | solution 1 for Spinor.positiveHalfSpinorSubmodule_map_spinRepresentation_eq_of_spinIsometryRepresentation_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:37:48.231126+00:00
-- url     : https://prove2.me/submissions/12a6c576-b004-43b6-a3e0-3a66fba147ac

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
theorem _root_.solution
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) {x y : spinGroup Q}
    (hxy : spinIsometryRepresentation (Q := Q) x = spinIsometryRepresentation (Q := Q) y)
    (L : Submodule K (positiveHalfSpinorModule (K := K) Q)) :
    L.map (positiveHalfSpinRepresentation (K := K) Q hQ hsplit x) =
      L.map (positiveHalfSpinRepresentation (K := K) Q hQ hsplit y) := by
  exact HyperbolicPresentation.positiveChiralSubmodule_map_spinRepresentation_eq_of_spinIsometryRepresentation_eq
    (K := K) (Q := Q) (P := splitWittPresentation (K := K) Q hQ hsplit)
    hxy L
end Spinor
