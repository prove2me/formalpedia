-- Prove2me | Definitions.hex_95.hex_a5.Def_CVQKD_Parallel_Reconciliation_Algebra_GaussExt
-- name    : CVQKD_Parallel_Reconciliation_Algebra_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:17:39.435124+00:00
-- url     : https://prove2.me/theorems/95a5ed1f-b39b-598b-8502-8852b9ef4c39
-- title:
--   CVQKD Gaussian definitions for Parallel / Reconciliation / Algebra (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.Algebra` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_Parallel_Reconciliation_Algebra` with the additional declarations required specifically by the Gaussian-modulation proof. Specifically, it provides `R_act_eq_frame`, `R_alpha_act`, `R_alpha_act_of_unit`, `R_mul_transpose`, `R_sub`, `act_R_transpose_norm`, `radius_smul_direction`, `reconstruct_block`, `reconstruct_direction`, `reconstruct_unit` (10 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.Algebra` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Reconciliation/Algebra.lean#L10-L181

import Definitions.hex_ac.hex_72.Def_CVQKD_Parallel_Reconciliation_Algebra
import Definitions.hex_6d.hex_50.Def_CVQKD_Parallel_Reconciliation_AlgebraGram
import Definitions.hex_d3.hex_51.Def_CVQKD_Parallel_Reconciliation_AlgebraGram_GaussExt
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable

noncomputable section

open scoped BigOperators Matrix
open Matrix WithLp

namespace CVQKD.Parallel.Reconciliation

/-- Multiplying `R_beta` by `v` is expanding `beta` in the literal frame. -/
theorem R_act_eq_frame (β v : Block) : act (R β) v = act (frame v) β := by
  ext row
  simp only [act_apply, R, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    frame, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- A homogeneous form of the exact forward identity; no unit-vector premise is hidden. -/
theorem R_alpha_act (u v : Block) : act (R (alpha u v)) v = (‖v‖ ^ 2) • u := by
  rw [R_act_eq_frame, alpha]
  change (act (frame v) ∘ₗ act (frame v)ᵀ) u = _
  rw [← Matrix.toLpLin_mul_same, frame_mul_transpose]
  simp

/-- Exact forward mapping for every unit direction and arbitrary target. -/
theorem R_alpha_act_of_unit (u v : Block) (hv : ‖v‖ = 1) :
    act (R (alpha u v)) v = u := by simp [R_alpha_act, hv]

/-- Linearity of the literal weighted matrices in their coefficient vector. -/
theorem R_sub (β γ : Block) : R (β - γ) = R β - R γ := by
  simp [R, sub_smul, Finset.sum_sub_distrib]

/-- The second Gram identity holds for every coefficient vector, including zero. -/
theorem R_mul_transpose (β : Block) :
    R β * (R β)ᵀ = (‖β‖ ^ 2) • (1 : BlockMatrix) := by
  by_cases hβ : β = 0
  · simp [hβ, R]
  · have hc : ‖β‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hβ)
    have hleft : ((‖β‖ ^ 2)⁻¹ • (R β)ᵀ) * R β = (1 : BlockMatrix) := by
      rw [Matrix.smul_mul, R_transpose_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hright := mul_eq_one_comm.1 hleft
    calc
      R β * (R β)ᵀ = (‖β‖ ^ 2) • (R β * ((‖β‖ ^ 2)⁻¹ • (R β)ᵀ)) := by
        rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
      _ = (‖β‖ ^ 2) • (1 : BlockMatrix) := by rw [hright]

/-- The transpose acts with exactly the Euclidean coefficient norm. -/
theorem act_R_transpose_norm (β u : Block) :
    ‖act (R β)ᵀ u‖ = ‖β‖ * ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg β) (norm_nonneg u))).mp
  calc
    ‖act (R β)ᵀ u‖ ^ 2 = (‖β‖ ^ 2) * ‖u‖ ^ 2 :=
      act_norm_sq _ _ (by simpa only [Matrix.transpose_transpose] using R_mul_transpose β) u
    _ = (‖β‖ * ‖u‖) ^ 2 := by ring

/-- Exact inverse reconstruction using the actual announced coefficients. -/
theorem reconstruct_unit (u v : Block) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    act (R (alpha u v))ᵀ u = v := by
  calc
    act (R (alpha u v))ᵀ u =
        act (R (alpha u v))ᵀ (act (R (alpha u v)) v) :=
      congrArg (act (R (alpha u v))ᵀ) (R_alpha_act_of_unit u v hv).symm
    _ = v := by
      change (act (R (alpha u v))ᵀ ∘ₗ act (R (alpha u v))) v = v
      rw [← Matrix.toLpLin_mul_same, R_transpose_mul, alpha_norm u v hu hv]
      simp

/-- The direction/radius decomposition remains valid on the zero block. -/
theorem radius_smul_direction (y : Block) : ‖y‖ • direction y = y := by
  by_cases h : y = 0
  · simp [h]
  · simp [direction, h, smul_smul, norm_ne_zero_iff.mpr h]

/-- Exact direction reconstruction, including the prescribed zero-block branch. -/
theorem reconstruct_direction (z : TargetBits) (y : Block) :
    act (R (blockAlpha z y))ᵀ (target z) = direction y :=
  reconstruct_unit _ _ (target_norm z) (direction_norm y)

/-- Exact block reconstruction, with no exclusion of zero inputs. -/
theorem reconstruct_block (z : TargetBits) (y : Block) :
    ‖y‖ • act (R (blockAlpha z y))ᵀ (target z) = y := by
  rw [reconstruct_direction, radius_smul_direction]

/- Actual axiom closure for each completed statement in this module. -/

end CVQKD.Parallel.Reconciliation


