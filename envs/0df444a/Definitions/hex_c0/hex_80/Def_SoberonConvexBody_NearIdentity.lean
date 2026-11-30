-- Prove2me | Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
-- name    : SoberonConvexBody_NearIdentity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:05:18.436426+00:00
-- url     : https://prove2.me/theorems/c080312a-0f65-5ae2-b187-d3303a2ec398
-- title:
--   Near Identity
-- statement:
--   Definitions and structural lemmas for Near Identity, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/NearIdentity.lean

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply


set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody
open scoped BigOperators
open Tensors
namespace NearIdentity
def normalMap {q : Fin 4 -> E4} (hq : IsONFrame q) (n : Fin 4 -> E4) :
    E4 →ₗ[Real] E4 where
  toFun x := WithLp.toLp 2 (fun i => inner Real (hq.toIsometry x) (n i))
  map_add' x y := by
    ext i
    simp [inner_add_left]
  map_smul' a x := by
    ext i
    simp [real_inner_smul_left]
@[simp] theorem normalMap_apply {q : Fin 4 -> E4} (hq : IsONFrame q)
    (n : Fin 4 -> E4) (x : E4) (i : Fin 4) :
    normalMap hq n x i = inner Real (hq.toIsometry x) (n i) := rfl
theorem injective (A : E4 →ₗ[Real] E4) (k : Real) (hk : k < 1)
    (hA : forall x, norm (A x-x) ≤ k*norm x) : Function.Injective A := by
  intro x y hxy
  have he : A (x-y) = 0 := by simp [map_sub, hxy]
  have hn := hA (x-y)
  rw [he, zero_sub, norm_neg] at hn
  have hz : norm (x-y) = 0 := by nlinarith [norm_nonneg (x-y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)
def equivalence (A : E4 →ₗ[Real] E4) (k : Real) (hk : k < 1)
    (hA : forall x, norm (A x-x) ≤ k*norm x) : E4 ≃ₗ[Real] E4 :=
  LinearEquiv.ofInjectiveEndo A (injective A k hk hA)
def jacobian (e : E4 ≃ₗ[Real] E4) : Real := |(LinearMap.det e.toLinearMap)⁻¹|
end NearIdentity
end SoberonConvexBody


