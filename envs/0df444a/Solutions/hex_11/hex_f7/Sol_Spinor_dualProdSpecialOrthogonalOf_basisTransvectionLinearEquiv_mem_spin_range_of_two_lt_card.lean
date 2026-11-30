-- Prove2me | solution 1 for Spinor.dualProdSpecialOrthogonalOf_basisTransvectionLinearEquiv_mem_spin_range_of_two_lt_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:19:55.18199+00:00
-- url     : https://prove2.me/submissions/0eb1a69f-93b3-4a02-ba07-8d04fdecade2

import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Theorems.hex_d1.hex_63.Thm_Spinor_spinSpecialOrthogonalRepresentation_basisTransvectionSpinOfDistinctAux
import Theorems.hex_f9.hex_9d.Thm_Spinor_exists_ne_ne_of_two_lt_card

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
namespace Spinor
theorem _root_.solution
    {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (hcard : 2 < Fintype.card ι)
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K) :
    dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (basisTransvectionLinearEquiv (K := K) (W := W) b t) ∈
      MonoidHom.range
        (spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W)) := by
  rcases exists_ne_ne_of_two_lt_card hcard t.i t.j with ⟨k, hki, hkj⟩
  refine ⟨basisTransvectionSpinOfDistinctAux (K := K) (W := W) b t hki hkj, ?_⟩
  exact spinSpecialOrthogonalRepresentation_basisTransvectionSpinOfDistinctAux
    (K := K) (W := W) b t hki hkj
end Spinor
