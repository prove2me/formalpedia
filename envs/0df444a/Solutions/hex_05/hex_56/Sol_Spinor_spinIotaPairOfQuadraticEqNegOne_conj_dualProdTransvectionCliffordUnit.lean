-- Prove2me | solution 1 for Spinor.spinIotaPairOfQuadraticEqNegOne_conj_dualProdTransvectionCliffordUnit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:21:52.194007+00:00
-- url     : https://prove2.me/submissions/0e252d4a-f890-4695-b28b-d5b4a288c474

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
import Theorems.hex_01.hex_09.Thm_Spinor_spinSpecialOrthogonalPairGenerator_eq_lineScalingLinearEquiv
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
    (f : Module.Dual K W) (w : W) (hf : f w = 1) (t : Kˣ)
    (δ : Module.Dual K W) (hδ : δ w = 0) :
    let Qd : QuadraticForm K (Module.Dual K W × W) := QuadraticForm.dualProd K W
    let s : spinGroup Qd :=
      spinIotaPairOfQuadraticEqNegOne (Q := Qd)
        (-(((t : K)⁻¹) • f), (t : K) • w) (-f, w)
        (by simpa [Qd, QuadraticForm.dualProd, hf])
        (by simpa [Qd, QuadraticForm.dualProd, hf])
    spinConjAlgEquiv (Q := Qd) s
        (((dualProdTransvectionCliffordUnit (K := K) (W := W) δ w hδ :
            (CliffordAlgebra Qd)ˣ) : CliffordAlgebra Qd)) =
      (((dualProdTransvectionCliffordUnit (K := K) (W := W) (((t : K) ^ 2) • δ) w
          (by simpa [smul_eq_mul, hδ]) : (CliffordAlgebra Qd)ˣ) : CliffordAlgebra Qd)) := by
  let Qd : QuadraticForm K (Module.Dual K W × W) := QuadraticForm.dualProd K W
  let s : spinGroup Qd :=
    spinIotaPairOfQuadraticEqNegOne (Q := Qd)
      (-(((t : K)⁻¹) • f), (t : K) • w) (-f, w)
      (by simpa [Qd, QuadraticForm.dualProd, hf])
      (by simpa [Qd, QuadraticForm.dualProd, hf])
  let aδ : Module.Dual K W × W := (δ, 0)
  let b : Module.Dual K W × W := (0, w)
  have hs_eq :
      spinSpecialOrthogonalRepresentationFiniteDimensional (Q := Qd) s =
        dualProdSpecialOrthogonalOfLinearEquiv (K := K)
          (lineScalingLinearEquiv (f := f) (w := w) hf (t ^ 2)) := by
    simpa [Qd, s, spinSpecialOrthogonalPairGenerator] using
      (spinSpecialOrthogonalPairGenerator_eq_lineScalingLinearEquiv
        (K := K) (W := W) (f := f) (w := w) hf (a := t) (b := (1 : Kˣ)))
  have haδ :
      (dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (lineScalingLinearEquiv (f := f) (w := w) hf (t ^ 2))).1 aδ = aδ := by
    rw [dualProdSpecialOrthogonalOfLinearEquiv_apply_lineScalingLinearEquiv
      (K := K) (W := W) (f := f) (w := w) hf (t := t ^ 2) (d := δ) (u := 0)]
    apply Prod.ext
    · ext x
      simp [aδ, hδ]
    · simp [aδ]
  have hb :
      (dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (lineScalingLinearEquiv (f := f) (w := w) hf (t ^ 2))).1 b =
          (0, ((t : K) ^ 2) • w) := by
    rw [dualProdSpecialOrthogonalOfLinearEquiv_apply_lineScalingLinearEquiv
      (K := K) (W := W) (f := f) (w := w) hf (t := t ^ 2) (d := 0) (u := w)]
    have hw :
        ((0 : Module.Dual K W), w + ((((↑(t ^ 2) : K) - 1) * f w) : K) • w) =
          (0, ((t : K) ^ 2) • w) := by
      apply Prod.ext
      · ext x
        simp
      · calc
          w + ((((↑(t ^ 2) : K) - 1) * f w) : K) • w = w + (((↑(t ^ 2) : K) - 1) : K) • w := by
            rw [hf, mul_one]
          _ = (((1 : K) + ((↑(t ^ 2) : K) - 1)) : K) • w := by
            rw [add_smul, one_smul]
          _ = ((t : K) ^ 2) • w := by simp
    simpa [b, hf] using hw
  have hδfixed :
      spinLinearRepresentation (Q := Qd) s aδ = aδ := by
    have h :=
      congrArg (fun e : Qd.specialOrthogonalGroup => e.1 aδ) hs_eq
    simpa [Qd, aδ, spinLinearRepresentation_apply,
      coe_spinSpecialOrthogonalRepresentationFiniteDimensional,
      spinIsometryRepresentation_apply, spinIsometryEquiv_apply] using h.trans haδ
  have hwscaled :
      spinLinearRepresentation (Q := Qd) s b = (0, ((t : K) ^ 2) • w) := by
    have h :=
      congrArg (fun e : Qd.specialOrthogonalGroup => e.1 b) hs_eq
    simpa [Qd, b, spinLinearRepresentation_apply,
      coe_spinSpecialOrthogonalRepresentationFiniteDimensional,
      spinIsometryRepresentation_apply, spinIsometryEquiv_apply] using h.trans hb
  have hιδ :
      spinConjAlgEquiv (Q := Qd) s (CliffordAlgebra.ι Qd aδ) =
        CliffordAlgebra.ι Qd aδ := by
    rw [spinConjAlgEquiv_apply, ← spinLinearEquiv_ι (Q := Qd) s aδ,
      ← spinLinearRepresentation_apply (Q := Qd) s, hδfixed]
  have hιw :
      spinConjAlgEquiv (Q := Qd) s (CliffordAlgebra.ι Qd b) =
        CliffordAlgebra.ι Qd (0, ((t : K) ^ 2) • w) := by
    rw [spinConjAlgEquiv_apply, ← spinLinearEquiv_ι (Q := Qd) s b,
      ← spinLinearRepresentation_apply (Q := Qd) s, hwscaled]
  rw [coe_dualProdTransvectionCliffordUnit, coe_dualProdTransvectionCliffordUnit]
  calc
    spinConjAlgEquiv (Q := Qd) s (1 + CliffordAlgebra.ι Qd aδ * CliffordAlgebra.ι Qd b) =
        1 + CliffordAlgebra.ι Qd aδ * CliffordAlgebra.ι Qd (0, ((t : K) ^ 2) • w) := by
          rw [map_add, map_one, map_mul, hιδ, hιw]
    _ = 1 + CliffordAlgebra.ι Qd ((((t : K) ^ 2) • δ), 0) * CliffordAlgebra.ι Qd b := by
      have ha :
          ((((t : K) ^ 2) • δ), (0 : W)) = ((t : K) ^ 2) • aδ := by
        ext <;> simp [aδ]
      have hb :
          ((0 : Module.Dual K W), ((t : K) ^ 2) • w) = ((t : K) ^ 2) • b := by
        ext <;> simp [b]
      rw [ha, hb, map_smul, map_smul]
      simp [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm]
end Spinor
