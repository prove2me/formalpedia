-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.spinRepresentation_ne_one_of_coe_eq_algebraMap_of_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:32:04.526303+00:00
-- url     : https://prove2.me/submissions/c3fa2fcf-62a2-4367-b9cb-9b5a60465fa9

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] Spinor.spinRepresentation_eq_one_iff



set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
namespace Spinor.HyperbolicPresentation
theorem _root_.solution [FiniteDimensional K V]
    (P : HyperbolicPresentation Q) (x : spinGroup Q) (r : K)
    (hx : (x : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) r) (hr : r ≠ 1) :
    P.spinRepresentation x ≠ 1 := by
  intro hspin
  have hx1 : x = 1 := (spinRepresentation_eq_one_iff (K := K) (Q := Q) P x).mp hspin
  apply hr
  apply cliffordAlgebraMap_injective (Q := Q)
  calc
    algebraMap K (CliffordAlgebra Q) r = (x : CliffordAlgebra Q) := hx.symm
    _ = ((1 : spinGroup Q) : CliffordAlgebra Q) := by
      exact congrArg (fun y : spinGroup Q => (y : CliffordAlgebra Q)) hx1
    _ = algebraMap K (CliffordAlgebra Q) 1 := rfl
end Spinor.HyperbolicPresentation
