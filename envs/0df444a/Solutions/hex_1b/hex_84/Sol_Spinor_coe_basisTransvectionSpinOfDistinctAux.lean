-- Prove2me | solution 1 for Spinor.coe_basisTransvectionSpinOfDistinctAux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:00:57.390736+00:00
-- url     : https://prove2.me/submissions/8c264bbc-fee4-4646-a052-12eacaefed87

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

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
namespace Spinor
theorem _root_.solution
    {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K)
    {k : ι} (hki : k ≠ t.i) (hkj : k ≠ t.j) :
    ((basisTransvectionSpinOfDistinctAux (K := K) (W := W) b t hki hkj :
      spinGroup (QuadraticForm.dualProd K W)) :
      CliffordAlgebra (QuadraticForm.dualProd K W)) =
      basisTransvectionCliffordUnit (K := K) (W := W) b t := rfl
end Spinor
