-- Prove2me | Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
-- name    : SoberonConvexBody_SphereParity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:05:04.227555+00:00
-- url     : https://prove2.me/theorems/357d0d90-e832-52d2-90be-34a730bafb0e
-- title:
--   Sphere Parity
-- statement:
--   Definitions and structural lemmas for Sphere Parity, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/SphereParity.lean

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
attribute [local simp] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty


set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
instance sphereVolume_finite : IsFiniteMeasure sphereVolume :=
  inferInstanceAs (IsFiniteMeasure ((volume : Measure V).toSphere))
def closedSign (x : Real) : Real := if 0 <= x then 1 else -1
@[simp] theorem abs_closedSign (x : Real) : abs (closedSign x) = 1 := by
  unfold closedSign
  split <;> norm_num
def coordinateCharacter (I : Finset (Fin 4)) (u : UnitSphere) : Real :=
  ∏ i ∈ I, closedSign ((u : V) i)
@[simp] theorem abs_coordinateCharacter (I : Finset (Fin 4)) (u : UnitSphere) :
    abs (coordinateCharacter I u) = 1 := by
  simp [coordinateCharacter, Finset.abs_prod]
def signFactor (b : Bool) : Real := if b then 1 else -1
abbrev SignQuad := Bool × Bool × Bool × Bool
def quadPattern (s : SignQuad) : Fin 4 -> Bool :=
  ![s.1, s.2.1, s.2.2.1, s.2.2.2]
def signChange (s : SignQuad) : V ≃ₗᵢ[Real] V where
  toFun x := WithLp.toLp 2 (fun i => signFactor (quadPattern s i) * x i)
  invFun x := WithLp.toLp 2 (fun i => signFactor (quadPattern s i) * x i)
  left_inv := by
    intro x
    ext i
    cases h : quadPattern s i <;> simp [PiLp.toLp_apply, signFactor, h]
  right_inv := by
    intro x
    ext i
    cases h : quadPattern s i <;> simp [PiLp.toLp_apply, signFactor, h]
  map_add' := by
    intro x y
    ext i
    simp [PiLp.toLp_apply, mul_add]
  map_smul' := by
    intro a x
    ext i
    simp [PiLp.toLp_apply, mul_left_comm]
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    cases h : quadPattern s i <;> simp [PiLp.toLp_apply, signFactor, h]
def cubeCharacter (I : Finset (Fin 4)) (s : SignQuad) : Real :=
  ∏ i ∈ I, signFactor (quadPattern s i)
def cubeCharacterZ (I : Finset (Fin 4)) (s : SignQuad) : Int :=
  ∏ i ∈ I, if quadPattern s i then 1 else -1
def cubeAverage (f : UnitSphere -> Real) (u : UnitSphere) : Real :=
  (1 / 16 : Real) * ∑ s : SignQuad, f (sphereMap (signChange s) u)
def framePolynomial (tau : Real) (q : Fin 4 -> V) (u : UnitSphere) : Real :=
  Tensors.tensorPolynomial tau
    (Tensors.linearCombination4 q ((u : V) 0) ((u : V) 1)
      ((u : V) 2) ((u : V) 3))
end SoberonConvexBody.SphereGeometry


