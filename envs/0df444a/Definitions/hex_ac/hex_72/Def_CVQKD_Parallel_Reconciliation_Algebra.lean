-- Prove2me | Definitions.hex_ac.hex_72.Def_CVQKD_Parallel_Reconciliation_Algebra
-- name    : CVQKD_Parallel_Reconciliation_Algebra
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:06:43.075291+00:00
-- url     : https://prove2.me/theorems/ac72257f-06b8-53df-9e71-62818910e840
-- title:
--   CVQKD definitions for Parallel / Reconciliation / Algebra
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.Algebra` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `act_norm_sq`, `alpha_norm`, `alpha_norm_sq`, `blockAlpha`, `blockAlpha_norm`, `defaultDirection`, `defaultDirection_norm`, `direction`, `direction_norm`, `direction_zero`, and 6 further auxiliary declarations (16 declarations in total).
--
--   Mathematically, these definitions belong to the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.Algebra` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Reconciliation/Algebra.lean#L33-L171

import Definitions.hex_6d.hex_50.Def_CVQKD_Parallel_Reconciliation_AlgebraGram
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable

noncomputable section

open scoped BigOperators Matrix
open Matrix WithLp

namespace CVQKD.Parallel.Reconciliation

/-- Squared norm identity for a real matrix with a scalar Gram matrix. -/
theorem act_norm_sq (M : BlockMatrix) (c : ℝ)
    (hM : Mᵀ * M = c • (1 : BlockMatrix)) (v : Block) :
    ‖act M v‖ ^ 2 = c * ‖v‖ ^ 2 := by
  have hdot : ‖act M v‖ ^ 2 =
      (ofLp v) ⬝ᵥ ((Mᵀ * M) *ᵥ ofLp v) := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_transpose_mulVec]
    simp [dotProduct, pow_two, Matrix.mulVec]
  rw [hdot, hM, EuclideanSpace.real_norm_sq_eq]
  simp [Matrix.smul_mulVec, dotProduct, Finset.mul_sum,
    pow_two, mul_left_comm]

/-- The announced coefficient norm is the product of the target and direction norms. -/
theorem alpha_norm_sq (u v : Block) :
    ‖alpha u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [alpha_eq_fixedTarget]
  exact act_norm_sq _ _ (fixedTarget_transpose_mul u) v

/-- The coefficients lie on the unit sphere when both inputs do. -/
theorem alpha_norm (u v : Block) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖alpha u v‖ = 1 := by
  have h := alpha_norm_sq u v
  rw [hu, hv] at h
  nlinarith [norm_nonneg (alpha u v)]

/-- A fresh target bit contributes `+1` for false and `-1` for true. -/
def target (z : TargetBits) : Block :=
  toLp 2 (fun i => (Real.sqrt 8)⁻¹ * if z i then -1 else 1)

@[simp] theorem target_norm (z : TargetBits) : ‖target z‖ = 1 := by
  have hcoord (i : Fin 8) : (target z i) ^ 2 = (1 : ℝ) / 8 := by
    change ((Real.sqrt 8)⁻¹ * if z i then -1 else 1) ^ 2 = _
    rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    cases z i <;> norm_num
  have h : ‖target z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [hcoord]
    norm_num
  nlinarith [norm_nonneg (target z)]

/-- The literal fixed-target orthogonal map as a real linear isometry. -/
def fixedTargetLinearIsometry (z : TargetBits) : Block →ₗᵢ[ℝ] Block where
  toLinearMap := act (fixedTargetMatrix (target z))
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg v)).mp
    simpa only [target_norm, one_pow, one_mul] using
      act_norm_sq _ _ (fixedTarget_transpose_mul (target z)) v

/-- The actual `O_z` map, with inverse given by the transpose of the literal matrix. -/
def fixedTargetIsometry (z : TargetBits) : Block ≃ₗᵢ[ℝ] Block := by
  let M := fixedTargetMatrix (target z)
  have hM : Mᵀ * M = 1 := by
    simpa only [M, target_norm, one_pow, one_smul] using fixedTarget_transpose_mul (target z)
  refine LinearIsometryEquiv.ofLinearIsometry (fixedTargetLinearIsometry z) (act Mᵀ) ?_ ?_
  · change act M ∘ₗ act Mᵀ = LinearMap.id
    rw [← Matrix.toLpLin_mul_same, mul_eq_one_comm.1 hM, Matrix.toLpLin_one]
  · change act Mᵀ ∘ₗ act M = LinearMap.id
    rw [← Matrix.toLpLin_mul_same, hM, Matrix.toLpLin_one]

@[simp] theorem fixedTargetIsometry_apply (z : TargetBits) (v : Block) :
    fixedTargetIsometry z v = act (fixedTargetMatrix (target z)) v := rfl

@[simp] theorem fixedTargetIsometry_symm_apply (z : TargetBits) (v : Block) :
    (fixedTargetIsometry z).symm v = act (fixedTargetMatrix (target z))ᵀ v := rfl

/-- The prescribed `e_1` direction on a zero block. -/
def defaultDirection : Block := EuclideanSpace.single 0 1

@[simp] theorem defaultDirection_norm : ‖defaultDirection‖ = 1 := by simp [defaultDirection]

/-- Actual normalization, with the manuscript's explicit zero-block branch. -/
def direction (y : Block) : Block :=
  if y = 0 then defaultDirection else ‖y‖⁻¹ • y

@[simp] theorem direction_zero : direction 0 = defaultDirection := by simp [direction]

@[simp] theorem direction_norm (y : Block) : ‖direction y‖ = 1 := by
  by_cases h : y = 0
  · simp [h]
  · simp [direction, h, norm_smul, norm_inv, norm_ne_zero_iff.mpr h]

/-- Bob's actual exact coefficient vector. -/
def blockAlpha (z : TargetBits) (y : Block) : Block := alpha (target z) (direction y)

@[simp] theorem blockAlpha_norm (z : TargetBits) (y : Block) : ‖blockAlpha z y‖ = 1 :=
  alpha_norm _ _ (target_norm z) (direction_norm y)

/- Actual axiom closure for each completed statement in this module. -/

end CVQKD.Parallel.Reconciliation


