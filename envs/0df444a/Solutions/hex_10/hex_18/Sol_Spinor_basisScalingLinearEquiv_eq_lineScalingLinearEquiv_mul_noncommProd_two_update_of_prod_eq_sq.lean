-- Prove2me | solution 1 for Spinor.basisScalingLinearEquiv_eq_lineScalingLinearEquiv_mul_noncommProd_two_update_of_prod_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:18:17.714144+00:00
-- url     : https://prove2.me/submissions/881286c1-bab8-42fd-a70b-17f261bc93bf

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
import Theorems.hex_b8.hex_1d.Thm_Spinor_basisScalingLinearEquiv_update_eq_lineScalingLinearEquiv
import Theorems.hex_c1.hex_76.Thm_Spinor_basisScalingLinearEquiv_eq_noncommProd_two_update_of_prod_eq_one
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
    (b : Module.Basis ι K W) (i : ι) (t : ι → Kˣ) (u : Kˣ)
    (hprod : (∏ j, t j) = u ^ 2) :
    basisScalingLinearEquiv (K := K) (W := W) b t =
      lineScalingLinearEquiv (f := b.coord i) (w := b i)
          (by simp [Module.Basis.coord_apply]) (u ^ 2) *
        (Finset.univ.erase i).noncommProd
          (fun j =>
            basisScalingLinearEquiv (K := K) (W := W) b
              (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹))
          (basisScalingLinearEquiv_two_update_pairwise (K := K) (W := W) (b := b) (i := i) (t := t)) := by
  let s : ι → Kˣ := Function.update t i (t i / u ^ 2)
  have hsprod : (∏ j, s j) = 1 := by
    have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
    have hsupdate :
        (∏ j, s j) = (t i / u ^ 2) * (Finset.univ.erase i).prod fun j => t j := by
      simpa only [s, Finset.erase_eq] using
        (Finset.prod_update_of_mem (s := Finset.univ) (i := i) hi t (t i / u ^ 2))
    calc
      (∏ j, s j) = (t i / u ^ 2) * (Finset.univ.erase i).prod fun j => t j := hsupdate
      _ = (t i / u ^ 2) * ((∏ j, t j) / t i) := by
        rw [Finset.prod_erase_eq_div (s := Finset.univ) (f := t) hi]
      _ = 1 := by
        rw [hprod]
        simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have hsplit : t = (Function.update (1 : ι → Kˣ) i (u ^ 2)) * s := by
    funext k
    apply Units.ext
    by_cases hki : k = i
    · subst hki
      simp [s, Function.update, div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm]
    · simp [s, Function.update, hki]
  have hsblocks :
      (Finset.univ.erase i).noncommProd
          (fun j =>
            basisScalingLinearEquiv (K := K) (W := W) b
              (Function.update (Function.update (1 : ι → Kˣ) j (s j)) i (s j)⁻¹))
          (basisScalingLinearEquiv_two_update_pairwise (K := K) (W := W) (b := b) (i := i) (t := s)) =
        (Finset.univ.erase i).noncommProd
          (fun j =>
            basisScalingLinearEquiv (K := K) (W := W) b
              (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹))
          (basisScalingLinearEquiv_two_update_pairwise (K := K) (W := W) (b := b) (i := i) (t := t)) := by
    refine Finset.noncommProd_congr rfl ?_
      (basisScalingLinearEquiv_two_update_pairwise (K := K) (W := W) (b := b) (i := i) (t := s))
    · intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [s, Function.update, hji]
  calc
    basisScalingLinearEquiv (K := K) (W := W) b t =
        basisScalingLinearEquiv (K := K) (W := W) b
          ((Function.update (1 : ι → Kˣ) i (u ^ 2)) * s) := by
            rw [hsplit]
    _ = basisScalingLinearEquiv (K := K) (W := W) b (Function.update (1 : ι → Kˣ) i (u ^ 2)) *
          basisScalingLinearEquiv (K := K) (W := W) b s := by
            rw [basisScalingLinearEquiv_mul]
    _ = lineScalingLinearEquiv (f := b.coord i) (w := b i)
          (by simp [Module.Basis.coord_apply]) (u ^ 2) *
          basisScalingLinearEquiv (K := K) (W := W) b s := by
            rw [basisScalingLinearEquiv_update_eq_lineScalingLinearEquiv]
    _ = lineScalingLinearEquiv (f := b.coord i) (w := b i)
          (by simp [Module.Basis.coord_apply]) (u ^ 2) *
          (Finset.univ.erase i).noncommProd
            (fun j =>
              basisScalingLinearEquiv (K := K) (W := W) b
                (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹))
            (basisScalingLinearEquiv_two_update_pairwise
              (K := K) (W := W) (b := b) (i := i) (t := t)) := by
              rw [basisScalingLinearEquiv_eq_noncommProd_two_update_of_prod_eq_one
                    (K := K) (W := W) (b := b) (i := i) (t := s) hsprod,
                  hsblocks]
end Spinor
