-- Prove2me | Definitions.hex_d5.hex_11.Def_MarkovScattering_AffineWordKernel
-- name    : MarkovScattering_AffineWordKernel
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:47:45.916723+00:00
-- url     : https://prove2.me/theorems/d511a3bb-01ee-5166-b377-40c59be6224e
-- title:
--   Affine word kernels and the stochastic region
-- statement:
--   An affine map sends adjacent kinematic coordinates to the word transition matrix. Fixing their sum gives the slice. The stochastic region consists of entrywise nonnegative matrices whose rows sum to one.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/WordAffineSlice.lean

import Definitions.hex_59.hex_ca.Def_MarkovScatteringPlanar_WordGeometry
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace MarkovScattering.WordGeometry

open WordChain

variable {m : ℕ} {K : Type*} [Field K]

private def coordinateSum (S : Finset (Fin m)) : (Fin m → K) →ₗ[K] K :=
  ∑ a ∈ S, LinearMap.proj a

@[simp] private theorem coordinateSum_apply (S : Finset (Fin m)) (y : Fin m → K) :
    coordinateSum S y = ∑ a ∈ S, y a := by simp [coordinateSum]

private def moveResponse (C : K) (w v : State m) : (Fin m → K) →ₗ[K] K :=
  if Child v w then ((m : K) * C)⁻¹ • coordinateSum (letters w) else 0

private theorem moves_add (c : Finset (Fin m) → K) (p q : Fin m → K) (w v : State m) :
    moves (slack c (q + p)) (scale c) w v =
      moveResponse (scale c) w v q + moves (slack c p) (scale c) w v := by
  by_cases h : Child v w
  · simp only [moves, moveResponse, h, if_pos, eraseRate, slack, Pi.add_apply,
      LinearMap.smul_apply, coordinateSum_apply, smul_eq_mul, Finset.sum_add_distrib,
      div_eq_mul_inv]
    ring
  · simp [moves, moveResponse, h]

private noncomputable def kernelResponse (C : K) :
    (Fin m → K) →ₗ[K] (State m → State m → K) :=
  LinearMap.pi fun w => LinearMap.pi fun v =>
    moveResponse C w v - (if w = v then ∑ u, moveResponse C w u else 0)

/-- The kinematic parameters map affinely to the transition kernel with fixed interval
weights. The diagonal incorporates the variation of the off-diagonal row sum. -/
noncomputable def affineKernel (c : Finset (Fin m) → K) :
    (Fin m → K) →ᵃ[K] (State m → State m → K) where
  toFun y := kernel (slack c y) (scale c)
  linear := kernelResponse (scale c)
  map_vadd' p q := by
    funext w v
    change kernel (slack c (q + p)) (scale c) w v =
      kernelResponse (scale c) q w v + kernel (slack c p) (scale c) w v
    simp only [kernel, kernelResponse, LinearMap.pi_apply, moves_add, Finset.sum_add_distrib,
      LinearMap.sub_apply]
    split_ifs <;> simp only [LinearMap.sum_apply, LinearMap.zero_apply] <;> ring

@[simp] theorem affineKernel_apply (c : Finset (Fin m) → K) (y : Fin m → K) :
    affineKernel c y = kernel (slack c y) (scale c) := rfl

/-- The positive slice's affine hyperplane. -/
noncomputable def slice (c : Finset (Fin m) → K) : AffineSubspace K (Fin m → K) where
  carrier := {y | ∑ a, y a = scale c}
  smul_vsub_vadd_mem' t p q r hp hq hr := by
    change ∑ a, (t * (p a - q a) + r a) = scale c
    change ∑ a, p a = scale c at hp
    change ∑ a, q a = scale c at hq
    change ∑ a, r a = scale c at hr
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hp, hq, hr,
      sub_self, mul_zero, zero_add]

@[simp] theorem mem_slice (c : Finset (Fin m) → K) (y : Fin m → K) :
    y ∈ slice c ↔ ∑ a, y a = scale c := Iff.rfl

section Ordered

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The row-stochastic kernels on the finite word state space. -/
def stochasticRegion (m : ℕ) : Set (State m → State m → K) :=
  {Q | (∀ w v, 0 ≤ Q w v) ∧ ∀ w, ∑ v, Q w v = 1}

end Ordered
end MarkovScattering.WordGeometry


