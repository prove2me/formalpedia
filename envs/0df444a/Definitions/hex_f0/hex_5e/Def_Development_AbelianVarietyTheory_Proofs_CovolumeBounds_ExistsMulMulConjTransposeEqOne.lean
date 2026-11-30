-- Prove2me | Definitions.hex_f0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMulMulConjTransposeEqOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:37:36.067342+00:00
-- url     : https://prove2.me/theorems/f05e51c6-04f1-4adc-a1d9-c7fdb391aebc
-- title:
--   Exists Mul Mul Conj Transpose Eq One
-- statement:
--   Definitions and structural lemmas for Exists Mul Mul Conj Transpose Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ExistsMulMulConjTransposeEqOne.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
namespace GlobalTheory.FiniteOrders
section Field
variable {K : Type*} [Field K] [StarRing K]
def normHom (K : Type*) [Field K] [StarRing K] : Kˣ →* Kˣ :=
  MonoidHom.mk' (fun z => z * star z) (by
    intro a b; rw [star_mul']; exact mul_mul_mul_comm _ _ _ _)
def quotHom (K : Type*) [Field K] [StarRing K] : Kˣ →* Kˣ :=
  MonoidHom.mk' (fun z => z / star z) (by
    intro a b; rw [star_mul']; exact mul_div_mul_comm _ _ _ _)
end Field
section Sphere
variable {K : Type*} [Field K] [StarRing K]
noncomputable def sphereCard (K : Type*) [Field K] [StarRing K] (n : ℕ) (c : K) : ℕ :=
  Nat.card {x : Fin n → K // ∑ i, x i * star (x i) = c}
end Sphere
section Frames
variable {K : Type*} [Field K] [StarRing K]
def IsOrthonormal {V : Type*} [AddCommGroup V] [Module K V] (h : V →ₗ[K] V →ₗ⋆[K] K)
    {ι : Type*} [DecidableEq ι] (s : ι → V) : Prop :=
  ∀ i j, h (s i) (s j) = if i = j then 1 else 0
section
variable {V : Type*} [AddCommGroup V] [Module K V] {h : V →ₗ[K] V →ₗ⋆[K] K}
abbrev perp (h : V →ₗ[K] V →ₗ⋆[K] K) (v : V) : Submodule K V := LinearMap.ker (h.flip v)
abbrev res (h : V →ₗ[K] V →ₗ⋆[K] K) (v : V) : perp h v →ₗ[K] perp h v →ₗ⋆[K] K :=
  h.domRestrict₁₂ (perp h v) (perp h v)
@[simp] theorem res_apply (v : V) (x y : perp h v) : res h v x y = h x y := rfl
end
universe u
end Frames
section Groups
variable {K : Type*} [Field K] [StarRing K]
def gramForm {ι : Type*} [Fintype ι] (H : Matrix ι ι K) :
    (ι → K) →ₗ[K] (ι → K) →ₗ⋆[K] K :=
  LinearMap.mk₂'ₛₗ (RingHom.id K) (starRingEnd K) (fun x y => x ⬝ᵥ H.mulVec (star y))
    (fun x x' y => add_dotProduct _ _ _)
    (fun c x y => by simp [smul_dotProduct])
    (fun x y y' => by simp [Matrix.mulVec_add, dotProduct_add])
    (fun c x y => by simp [Matrix.mulVec_smul, dotProduct_smul, starRingEnd_apply])
section Abstract
variable {V : Type*} [AddCommGroup V] [Module K V] {h : V →ₗ[K] V →ₗ⋆[K] K}
end Abstract
end Groups
section Linear
variable {F : Type*} [Field F] [Finite F]
end Linear
section Frobenius
@[reducible] noncomputable def frobeniusStarRing (F K : Type*) [Field F] [Fintype F] [Field K]
    [Algebra F K] (h2 : finrank F K = 2) : StarRing K :=
  haveI : FiniteDimensional F K := Module.finite_of_finrank_pos (by omega)
  haveI : Finite K := Module.finite_of_finite F
  { star := FiniteField.frobeniusAlgEquivOfAlgebraic F K
    star_involutive := fun x => by
      have h := pow_orderOf_eq_one (FiniteField.frobeniusAlgEquivOfAlgebraic F K)
      rw [FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, h2] at h
      exact DFunLike.congr_fun h x
    star_mul := fun x y => by rw [map_mul, mul_comm]
    star_add := fun x y => map_add _ x y }
end Frobenius
end GlobalTheory.FiniteOrders


