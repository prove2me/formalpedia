-- Prove2me | Definitions.hex_b6.hex_b3.Def_CVQKD_Parallel_ClippingAssembly_Gentle
-- name    : CVQKD_Parallel_ClippingAssembly_Gentle
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:12:57.175519+00:00
-- url     : https://prove2.me/theorems/b6b35fe9-1f90-5b38-b796-a5e4237080bb
-- title:
--   CVQKD Gaussian definitions for Parallel / ClippingAssembly / Gentle
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.ClippingAssembly.Gentle` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Homogeneous rank-one disturbance in the genuine, unhalved Hermitian trace norm. The Hilbert space is arbitrary and complete. No bound on the norm of the input vector, finite-dimensional reduction, or commutation of independent filters is assumed. Specifically, it provides `vectorCross`, `vectorCrossBilin`, `vectorCrossBilin_apply`, `vectorCross_norm_le_square`, `vectorCross_operator` (5 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.ClippingAssembly.Gentle` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/ClippingAssembly/Gentle.lean#L16-L63

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_57.hex_c3.Def_CVQKD_TraceClass_TraceNormSandwich
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity

/-! Homogeneous rank-one disturbance in the genuine, unhalved Hermitian
trace norm. The Hilbert space is arbitrary and complete. No bound on the
norm of the input vector, finite-dimensional reduction, or commutation of
independent filters is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap InnerProductSpace NormedSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Real polarization of rank-one Hermitian operators. -/
def vectorCross (a b : H) : HermitianTC H :=
  (1 / 2 : ℝ) • (rankOneHermitian (a + b) - rankOneHermitian (a - b))

theorem vectorCross_operator (a b : H) :
    operator (vectorCross a b) = rankOne ℂ a b + rankOne ℂ b a := by
  ext x
  simp only [vectorCross, map_smul, map_sub, rankOneHermitian_operator,
    smul_apply, sub_apply, add_apply, rankOne_apply, inner_add_left]
  module

def vectorCrossBilin : H →ₗ[ℝ] H →ₗ[ℝ] HermitianTC H :=
  LinearMap.mk₂ ℝ vectorCross
    (by
      intro a b c
      apply operator_injective
      ext x
      simp only [vectorCross_operator, map_add, add_apply, rankOne_apply]
      module)
    (by
      intro c a b
      apply operator_injective
      ext x
      simp only [vectorCross_operator, map_smul, smul_apply, add_apply,
        rankOne_apply, inner_smul_left_eq_smul]
      match_scalars <;> (try simp only [Algebra.smul_def]) <;> ring)
    (by
      intro a b c
      apply operator_injective
      ext x
      simp only [vectorCross_operator, map_add, add_apply, rankOne_apply]
      module)
    (by
      intro c a b
      apply operator_injective
      ext x
      simp only [vectorCross_operator, map_smul, smul_apply, add_apply,
        rankOne_apply, inner_smul_left_eq_smul]
      match_scalars <;> (try simp only [Algebra.smul_def]) <;> ring)

@[simp] theorem vectorCrossBilin_apply (a b : H) : vectorCrossBilin a b = vectorCross a b := rfl

theorem vectorCross_norm_le_square (a b : H) :
    ‖vectorCross a b‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h := norm_sub_le (rankOneHermitian (a + b)) (rankOneHermitian (a - b))
  simp only [rankOneHermitian_norm] at h
  rw [vectorCross, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  nlinarith [parallelogram_law_with_norm ℂ a b]

end CVQKD.Parallel.ClippingAssembly


