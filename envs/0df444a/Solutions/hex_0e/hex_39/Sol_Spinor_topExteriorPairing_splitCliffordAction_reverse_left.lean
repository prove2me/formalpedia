-- Prove2me | solution 1 for Spinor.topExteriorPairing_splitCliffordAction_reverse_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:19:33.76675+00:00
-- url     : https://prove2.me/submissions/e3331108-fdc7-4469-bd31-ac1b84f2b07e

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Theorems.hex_c0.hex_2d.Thm_Spinor_topExteriorPairing_splitGeneratorAction_left
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot



set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (W : Submodule K V)
    [FiniteDimensional K W]
    (a : CliffordAlgebra (QuadraticForm.dualProd K W))
    (x y : IsotropicExteriorModel (K := K) W) :
    ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
        (splitCliffordAction (K := K) W (CliffordAlgebra.reverse a) x) y =
      ExteriorAlgebra.topExteriorPairing (K := K) (M := W) x
        (splitCliffordAction (K := K) W a y) := by
  revert x y
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r =>
      intro x y
      simp [ExteriorAlgebra.topExteriorPairing, Algebra.smul_def, mul_assoc]
  | add a b ha hb =>
      intro x y
      simp [map_add, ha, hb]
  | ι_mul a z ha =>
      intro x y
      calc
        ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
            (splitCliffordAction (K := K) W
              (CliffordAlgebra.reverse
                (CliffordAlgebra.ι (QuadraticForm.dualProd K W) z * a)) x) y =
          ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
            (splitCliffordAction (K := K) W (CliffordAlgebra.reverse a)
              (splitGeneratorAction (K := K) W z x)) y := by
            simp [CliffordAlgebra.reverse.map_mul, map_mul]
        _ = ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
            (splitGeneratorAction (K := K) W z x)
            (splitCliffordAction (K := K) W a y) := by
            exact ha (splitGeneratorAction (K := K) W z x) y
        _ = ExteriorAlgebra.topExteriorPairing (K := K) (M := W) x
            (splitGeneratorAction (K := K) W z
              (splitCliffordAction (K := K) W a y)) := by
            exact topExteriorPairing_splitGeneratorAction_left (K := K) (W := W)
              z x (splitCliffordAction (K := K) W a y)
        _ = ExteriorAlgebra.topExteriorPairing (K := K) (M := W) x
            (splitCliffordAction (K := K) W
              (CliffordAlgebra.ι (QuadraticForm.dualProd K W) z * a) y) := by
            simp [map_mul]
end Spinor
