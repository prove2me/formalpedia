-- Prove2me | solution 1 for Spinor.basisScalingLinearEquiv_eq_noncommProd_two_update_of_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:15:16.303726+00:00
-- url     : https://prove2.me/submissions/b4ace010-cdd4-4af9-8ed1-a57fcd92c775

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
import Theorems.hex_38.hex_a0.Thm_Spinor_twoUpdateScaling_pairwise
import Theorems.hex_6e.hex_4e.Thm_Spinor_twoUpdateScaling_prod_eq_of_base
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
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution
    (b : Module.Basis ι K W) (i : ι) (t : ι → Kˣ)
    (hbase : t i = (Finset.univ.erase i).prod fun j => (t j)⁻¹) :
    basisScalingLinearEquiv (K := K) (W := W) b t =
      (Finset.univ.erase i).noncommProd
        (fun j =>
          basisScalingLinearEquiv (K := K) (W := W) b
            (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹))
        (basisScalingLinearEquiv_two_update_pairwise (K := K) (W := W) (b := b) (i := i) (t := t)) := by
  let u : ι → ι → Kˣ := fun j =>
    Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹
  have hprod : ((Finset.univ.erase i).prod u) = t := by
    simpa [u] using twoUpdateScaling_prod_eq_of_base (K := K) (i := i) (t := t) hbase
  have hcomm : (Finset.univ.erase i : Set ι).Pairwise fun j k => Commute (u j) (u k) := by
    simpa [u] using twoUpdateScaling_pairwise (K := K) (i := i) (t := t)
  calc
    basisScalingLinearEquiv (K := K) (W := W) b t =
        basisScalingLinearEquivHom (K := K) (W := W) b
          ((Finset.univ.erase i).noncommProd u hcomm) := by
            rw [Finset.noncommProd_eq_prod, hprod]
            rfl
    _ = (Finset.univ.erase i).noncommProd
          (fun j =>
            basisScalingLinearEquiv (K := K) (W := W) b
              (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹))
          (basisScalingLinearEquiv_two_update_pairwise
            (K := K) (W := W) (b := b) (i := i) (t := t)) := by
              exact Finset.map_noncommProd (s := Finset.univ.erase i) (f := u) hcomm
                (g := basisScalingLinearEquivHom (K := K) (W := W) b)
end Spinor
