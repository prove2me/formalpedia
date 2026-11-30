-- Prove2me | Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
-- name    : SoberonConvexBody_SphereMeasure
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:56:07.959733+00:00
-- url     : https://prove2.me/theorems/b5720f8e-8e16-5f15-88c0-3975895005f7
-- title:
--   Sphere Measure
-- statement:
--   Definitions and structural lemmas for Sphere Measure, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereMeasure.lean

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero


set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
abbrev V := Tensors.E4
abbrev UnitSphere := ↥(Metric.sphere (0 : V) 1)
def sphereVolume : Measure UnitSphere := (volume : Measure V).toSphere
@[simp] theorem norm_coe (u : UnitSphere) : norm (u : V) = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using u.property
def sphereMap (e : V ≃ₗᵢ[Real] V) : UnitSphere ≃ₜ UnitSphere where
  toEquiv := {
    toFun := fun u => ⟨e (u : V), by
      change dist (e (u : V)) 0 = 1
      rw [dist_zero_right, e.norm_map, norm_coe]⟩
    invFun := fun u => ⟨e.symm (u : V), by
      change dist (e.symm (u : V)) 0 = 1
      rw [dist_zero_right, e.symm.norm_map, norm_coe]⟩
    left_inv := by
      intro u
      apply Subtype.ext
      exact e.symm_apply_apply (u : V)
    right_inv := by
      intro u
      apply Subtype.ext
      exact e.apply_symm_apply (u : V) }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
@[simp] theorem sphereMap_coe (e : V ≃ₗᵢ[Real] V) (u : UnitSphere) :
    ((sphereMap e u : UnitSphere) : V) = e (u : V) := rfl
@[simp] theorem sphereMap_symm_coe (e : V ≃ₗᵢ[Real] V) (u : UnitSphere) :
    (((sphereMap e).symm u : UnitSphere) : V) = e.symm (u : V) := rfl
def coordinateKernel (i : Fin 4) : Submodule Real V where
  carrier := {x | x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x i = 0 at hx
    change y i = 0 at hy
    change (x + y) i = 0
    simp [hx, hy]
  smul_mem' := by
    intro a x hx
    change x i = 0 at hx
    change (a • x) i = 0
    simp [hx]
def absCoordinateProduct (I : Finset (Fin 4)) (u : UnitSphere) : Real :=
  ∏ i ∈ I, abs ((u : V) i)
def coordinateMoment (I : Finset (Fin 4)) : Real :=
  ∫ u, absCoordinateProduct I u ∂ sphereVolume
def balancedPoint : UnitSphere :=
  ⟨WithLp.toLp 2 (fun _ : Fin 4 => (1 / 2 : Real)), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hn : ‖(WithLp.toLp 2 (fun _ : Fin 4 => (1 / 2 : Real)) : V)‖^2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_four]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 4 => (1 / 2 : Real)) : V)]⟩
def coordinateReflection (i : Fin 4) : V ≃ₗᵢ[Real] V where
  toFun x := WithLp.toLp 2 (fun j => if j = i then -x j else x j)
  invFun x := WithLp.toLp 2 (fun j => if j = i then -x j else x j)
  left_inv := by
    intro x
    ext j
    by_cases h : j = i <;> simp [PiLp.toLp_apply, h]
  right_inv := by
    intro x
    ext j
    by_cases h : j = i <;> simp [PiLp.toLp_apply, h]
  map_add' := by
    intro x y
    ext j
    by_cases h : j = i <;> simp [PiLp.toLp_apply, h, add_comm]
  map_smul' := by
    intro a x
    ext j
    by_cases h : j = i <;> simp [PiLp.toLp_apply, h]
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i <;> simp [PiLp.toLp_apply, h]
end SoberonConvexBody.SphereGeometry


