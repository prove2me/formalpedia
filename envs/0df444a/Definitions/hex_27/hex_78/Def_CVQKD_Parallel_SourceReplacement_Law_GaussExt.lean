-- Prove2me | Definitions.hex_27.hex_78.Def_CVQKD_Parallel_SourceReplacement_Law_GaussExt
-- name    : CVQKD_Parallel_SourceReplacement_Law_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:03.217636+00:00
-- url     : https://prove2.me/theorems/27789f50-e6ba-54cf-aa3b-2590aca35134
-- title:
--   CVQKD Gaussian definitions for Parallel / SourceReplacement / Law (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.SourceReplacement.Law` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_Parallel_SourceReplacement_Law` with the additional declarations required specifically by the Gaussian-modulation proof. Exact ordinary-volume record law and its real change of variables to the manuscript's normalized Gaussian modulation law. Specifically, it provides `modulationVariance`, `preparationEquiv`, `preparationMeasurableEquiv`, `preparationMeasurableEquiv_apply`, `preparationMeasurableEquiv_symm_apply`, `preparation_abs_det`, `preparation_inverse`, `preparation_right_inverse`, `preparation_toLinearMap` (9 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.SourceReplacement.Law` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/SourceReplacement/Law.lean#L104-L219

import Definitions.hex_42.hex_ba.Def_CVQKD_Parallel_SourceReplacement_Law
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Exact ordinary-volume record law and its real change of variables to the
manuscript's normalized Gaussian modulation law. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open MeasureTheory
namespace CVQKD.Parallel.SourceReplacement
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem preparation_inverse (n : ℕ) (p : Parameter) (x : Outcome n) :
    (p.val : ℂ)⁻¹ • conjugateRecord n (preparation n p x) = x := by
  ext i
  simp only [preparation, conjugateRecord_apply, PiLp.smul_apply, smul_eq_mul,
    map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr p.pos.ne') _

theorem preparation_right_inverse (n : ℕ) (p : Parameter) (m : Outcome n) :
    preparation n p ((p.val : ℂ)⁻¹ • conjugateRecord n m) = m := by
  ext i
  simp only [preparation, conjugateRecord_apply, PiLp.smul_apply, smul_eq_mul,
    map_mul, map_inv₀, Complex.conj_ofReal, starRingEnd_self_apply]
  exact mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr p.pos.ne') _

def preparationEquiv (n : ℕ) (p : Parameter) : Outcome n ≃ₗ[ℝ] Outcome n where
  toFun := preparation n p
  invFun m := (p.val : ℂ)⁻¹ • conjugateRecord n m
  left_inv := preparation_inverse n p
  right_inv := preparation_right_inverse n p
  map_add' x y := by ext i; simp [preparation, conjugateRecord]
  map_smul' c x := by ext i; simp [preparation, conjugateRecord, Complex.real_smul, mul_left_comm]

def preparationMeasurableEquiv (n : ℕ) (p : Parameter) : Outcome n ≃ᵐ Outcome n :=
  (preparationEquiv n p).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

@[simp] theorem preparationMeasurableEquiv_apply (n : ℕ) (p : Parameter) (x : Outcome n) :
    preparationMeasurableEquiv n p x = preparation n p x := rfl

theorem preparation_toLinearMap (n : ℕ) (p : Parameter) :
    (preparationEquiv n p).toLinearMap = p.val • (conjugationIsometry n).toLinearMap := by
  ext x i
  simp [preparationEquiv, preparation, conjugationIsometry, Complex.real_smul]

/-- The absolute real Jacobian is λ^(2n), including the conjugation reflection. -/
theorem preparation_abs_det (n : ℕ) (p : Parameter) :
    |(preparationEquiv n p).toLinearMap.det| = p.val ^ (2 * n) := by
  have hc : (conjugationIsometry n).toLinearMap.normDet = 1 :=
    (conjugationIsometry n).toLinearIsometry.normDet_eq_one
  rw [preparation_toLinearMap, LinearMap.det_smul, abs_mul,
    abs_of_pos (pow_pos p.pos _), ← LinearMap.normDet_eq_abs_det, hc, mul_one, real_dimension]

/-- Literal modulation variance in Section 10. -/
def modulationVariance (p : Parameter) : ℝ := p.val ^ 2 / (1 - p.val ^ 2)

@[simp] theorem preparationMeasurableEquiv_symm_apply (n : ℕ) (p : Parameter) (m : Outcome n) :
    (preparationMeasurableEquiv n p).symm m = (p.val : ℂ)⁻¹ • conjugateRecord n m := rfl

end CVQKD.Parallel.SourceReplacement


