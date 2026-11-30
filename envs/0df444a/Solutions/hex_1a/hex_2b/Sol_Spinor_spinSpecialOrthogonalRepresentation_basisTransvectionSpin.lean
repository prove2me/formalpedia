-- Prove2me | solution 1 for Spinor.spinSpecialOrthogonalRepresentation_basisTransvectionSpin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:16:00.130138+00:00
-- url     : https://prove2.me/submissions/3f679ce1-4937-4c44-bd52-8825716876c0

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
import Theorems.hex_9b.hex_1b.Thm_Spinor_basisTransvectionCliffordUnit_conjAct_eq_basisTransvectionLinearEquiv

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
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K) :
    spinSpecialOrthogonalRepresentationFiniteDimensional (Q := QuadraticForm.dualProd K W)
        (basisTransvectionSpin (K := K) (W := W) b t) =
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (basisTransvectionLinearEquiv (K := K) (W := W) b t) := by
  let xU : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ :=
    basisTransvectionCliffordUnit (K := K) (W := W) b t
  let s : spinGroup (QuadraticForm.dualProd K W) :=
    basisTransvectionSpin (K := K) (W := W) b t
  change spinSpecialOrthogonalRepresentationFiniteDimensional (Q := QuadraticForm.dualProd K W) s =
    dualProdSpecialOrthogonalOfLinearEquiv (K := K)
      (basisTransvectionLinearEquiv (K := K) (W := W) b t)
  apply Subtype.ext
  apply DFunLike.ext
  intro z
  apply cliffordIota_injective (Q := QuadraticForm.dualProd K W)
  have hUnits : spinGroup.toUnits s = xU := by
    ext
    rfl
  rw [coe_spinSpecialOrthogonalRepresentationFiniteDimensional]
  rw [spinIsometryRepresentation_apply, spinIsometryEquiv_apply]
  rw [spinLinearRepresentation_apply, spinLinearEquiv_ι]
  rw [hUnits]
  exact basisTransvectionCliffordUnit_conjAct_eq_basisTransvectionLinearEquiv
    (K := K) (W := W) b t (d := z.1) (u := z.2)
end Spinor
