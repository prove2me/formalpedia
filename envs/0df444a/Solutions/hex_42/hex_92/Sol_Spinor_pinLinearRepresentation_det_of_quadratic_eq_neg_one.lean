-- Prove2me | solution 1 for Spinor.pinLinearRepresentation_det_of_quadratic_eq_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:21:27.241038+00:00
-- url     : https://prove2.me/submissions/8d973c4f-1139-4576-ab7a-56133fea603f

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
import Theorems.hex_8d.hex_ec.Thm_Spinor_pinLinearRepresentation_mapQ_span_singleton_eq_neg_id_of_quadratic_eq_neg_one
import Theorems.hex_ea.hex_a5.Thm_Spinor_pinLinearRepresentation_restrict_span_singleton_eq_id_of_quadratic_eq_neg_one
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
namespace Spinor
theorem _root_.solution
    (a : V) (hq : Q a = -1) :
    LinearMap.det
        ((((pinLinearRepresentation (Q := Q)
            ⟨CliffordAlgebra.ι Q a, iota_mem_pinGroup_of_quadratic_eq_neg_one (Q := Q) a hq⟩) :
              V ≃ₗ[K] V) : V →ₗ[K] V)) =
      (-1 : K) ^ Module.finrank K (V ⧸ (K ∙ a)) := by
  let f : V →ₗ[K] V :=
    (((pinLinearRepresentation (Q := Q)
        ⟨CliffordAlgebra.ι Q a, iota_mem_pinGroup_of_quadratic_eq_neg_one (Q := Q) a hq⟩) :
          V ≃ₗ[K] V) : V →ₗ[K] V)
  let p : Submodule K V := K ∙ a
  change LinearMap.det f = (-1 : K) ^ Module.finrank K (V ⧸ p)
  have hp : p ≤ p.comap f := by
    simpa [p, f] using
      pinLinearRepresentation_span_singleton_le_comap_of_quadratic_eq_neg_one (Q := Q) a hq
  have hrestrict : f.restrict hp = LinearMap.id := by
    simpa [p, f] using
      pinLinearRepresentation_restrict_span_singleton_eq_id_of_quadratic_eq_neg_one (Q := Q) a hq
  have hmapQ : p.mapQ p f hp = (-1 : K) • LinearMap.id := by
    simpa [p, f] using
      pinLinearRepresentation_mapQ_span_singleton_eq_neg_id_of_quadratic_eq_neg_one (Q := Q) a hq
  calc
    LinearMap.det f = LinearMap.det (f.restrict hp) * LinearMap.det (p.mapQ p f hp) := by
      simpa [p, f] using LinearMap.det_eq_det_mul_det (W := p) f hp
    _ = 1 * LinearMap.det ((-1 : K) • (LinearMap.id : (V ⧸ p) →ₗ[K] (V ⧸ p))) := by
      simp [hrestrict, hmapQ]
    _ = (-1 : K) ^ Module.finrank K (V ⧸ p) := by
      rw [LinearMap.det_smul, LinearMap.det_id]
      simp
end Spinor
