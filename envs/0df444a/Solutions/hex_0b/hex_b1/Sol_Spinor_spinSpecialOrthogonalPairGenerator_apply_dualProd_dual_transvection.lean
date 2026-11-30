-- Prove2me | solution 1 for Spinor.spinSpecialOrthogonalPairGenerator_apply_dualProd_dual_transvection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:22:03.216479+00:00
-- url     : https://prove2.me/submissions/79203dc7-e062-45f5-b88d-0d63f0ae6266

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
import Theorems.hex_23.hex_d7.Thm_Spinor_spinSpecialOrthogonalPairGenerator_apply_dualProd
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff



set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
namespace Spinor
theorem _root_.solution
    (f δ : Module.Dual K W) (w : W) (hf : f w = 1) (hδ : δ w = 0) :
    (spinSpecialOrthogonalPairGenerator (Q := QuadraticForm.dualProd K W)
        (-(f + δ), w) (-f, w)
        (by simp [QuadraticForm.dualProd, hf, hδ])
        (by simp [QuadraticForm.dualProd, hf])).1
        (-f, 0) =
      (-(f + δ), 0) := by
  rw [spinSpecialOrthogonalPairGenerator_apply_dualProd
    (f := f) (δ := δ) (w := w) hf hδ (d := -f) (u := 0)]
  ext <;> simp [hf, add_comm]
end Spinor
