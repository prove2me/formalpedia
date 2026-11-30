-- Prove2me | solution 1 for Spinor.topExteriorPairing_contractionAction_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:18:15.220319+00:00
-- url     : https://prove2.me/submissions/cdc13bdf-efd5-4857-a869-b7dede3d65e4

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Theorems.hex_58.hex_3b.Thm_Spinor_topExteriorPairing_wedgeAction_left
import Theorems.hex_29.hex_63.Thm_Spinor_topExteriorCoeff_contractionAction_eq_zero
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
    [FiniteDimensional K W] (d : Module.Dual K W)
    (x y : IsotropicExteriorModel (K := K) W) :
    ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
        (contractionAction (K := K) W d x) y =
      ExteriorAlgebra.topExteriorPairing (K := K) (M := W) x
        (contractionAction (K := K) W d y) := by
  revert y
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
      intro y
      rw [contractionAction_algebraMap]
      simp only [map_zero, ExteriorAlgebra.topExteriorPairing_apply,
        CliffordAlgebra.reverse.commutes, zero_mul]
      rw [← Algebra.smul_def]
      simp [topExteriorCoeff_contractionAction_eq_zero (K := K) (W := W) d y]
  | add x z hx hz =>
      intro y
      simp [map_add, hx, hz]
  | ι_mul x w hx =>
      intro y
      calc
        ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
            (contractionAction (K := K) W d ((ExteriorAlgebra.ι K) w * x)) y =
          ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
            (d w • x - (ExteriorAlgebra.ι K) w * contractionAction (K := K) W d x) y := by
              rw [contractionAction_ι_mul]
        _ = d w * ExteriorAlgebra.topExteriorPairing (K := K) (M := W) x y -
            ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
              ((ExteriorAlgebra.ι K) w * contractionAction (K := K) W d x) y := by
              simp
        _ = d w * ExteriorAlgebra.topExteriorPairing (K := K) (M := W) x y -
            ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
              (contractionAction (K := K) W d x) ((ExteriorAlgebra.ι K) w * y) := by
              have hwedge :=
                topExteriorPairing_wedgeAction_left (K := K) (W := W) w
                  (contractionAction (K := K) W d x) y
              simpa [wedgeAction_apply] using
                congrArg
                  (fun t =>
                    d w * ExteriorAlgebra.topExteriorPairing (K := K) (M := W) x y - t)
                  hwedge
        _ = d w * ExteriorAlgebra.topExteriorPairing (K := K) (M := W) x y -
            ExteriorAlgebra.topExteriorPairing (K := K) (M := W) x
              (contractionAction (K := K) W d ((ExteriorAlgebra.ι K) w * y)) := by
              rw [hx ((ExteriorAlgebra.ι K) w * y)]
        _ = ExteriorAlgebra.topExteriorPairing (K := K) (M := W) x
            ((ExteriorAlgebra.ι K) w * contractionAction (K := K) W d y) := by
              rw [contractionAction_ι_mul]
              simp only [map_sub, map_smul]
              ring
        _ = ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
            ((ExteriorAlgebra.ι K) w * x) (contractionAction (K := K) W d y) := by
              simpa [wedgeAction_apply] using
                (topExteriorPairing_wedgeAction_left (K := K) (W := W) w x
                  (contractionAction (K := K) W d y)).symm
end Spinor
