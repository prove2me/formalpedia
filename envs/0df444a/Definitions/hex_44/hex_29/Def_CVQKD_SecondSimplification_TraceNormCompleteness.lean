-- Prove2me | Definitions.hex_44.hex_29.Def_CVQKD_SecondSimplification_TraceNormCompleteness
-- name    : CVQKD_SecondSimplification_TraceNormCompleteness
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:22.642095+00:00
-- url     : https://prove2.me/theorems/4429fd60-71f0-5c14-89be-af8a05b23c94
-- title:
--   CVQKD Gaussian definitions for SecondSimplification / TraceNormCompleteness
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.SecondSimplification.TraceNormCompleteness` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Completeness of the existing Hermitian trace norm. Positive summation uses the ambient operator integral and positive-trace Tonelli proved before any completeness instance for this space. No assertion concerns the inherited operator norm on `TC H`. Import this module explicitly to activate the instance. Specifically, it provides `hermitianTC_completeSpace`, `hermitianTC_summable_of_norm`, `traceNormCompleteSpace` (3 declarations in total).
--
--   Mathematically, these definitions belong to the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.SecondSimplification.TraceNormCompleteness` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/TraceNormCompleteness.lean#L17-L51

import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Theorems.hex_1e.hex_86.Thm_CVQKD_TraceClass_HermitianTC_densityIntegral_count_hasSum
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Completeness of the existing Hermitian trace norm. Positive summation
uses the ambient operator integral and positive-trace Tonelli proved before
any completeness instance for this space. No assertion concerns the inherited
operator norm on `TC H`. Import this module explicitly to activate the instance. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Topology
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

/-- Every norm-absolutely-summable sequence converges in the genuine unhalved
trace norm. The two positive sums exist by the pre-completeness integral. -/
theorem hermitianTC_summable_of_norm {u : ℕ → HermitianTC H}
    (hu : Summable (fun j => ‖u j‖)) : Summable u := by
  have hdec (j : ℕ) : ∃ A B : HermitianTC H,
      Positive A ∧ Positive B ∧ u j = A - B ∧
        realTrace A + realTrace B < ‖u j‖ + (1 / (2 : ℝ)) ^ j :=
    exists_decomposition_lt (lt_add_of_pos_right _ (by positivity))
  choose A B hA hB hAB hcost using hdec
  have hmajor := hu.add summable_geometric_two
  have hAs : Summable (fun j => ‖A j‖) := by
    apply Summable.of_nonneg_of_le (fun j => norm_nonneg (A j)) _ hmajor
    intro j
    change traceNorm (A j) ≤ _
    rw [(hA j).traceNorm_eq]
    linarith [(hB j).trace_nonneg, hcost j]
  have hBs : Summable (fun j => ‖B j‖) := by
    apply Summable.of_nonneg_of_le (fun j => norm_nonneg (B j)) _ hmajor
    intro j
    change traceNorm (B j) ≤ _
    rw [(hB j).traceNorm_eq]
    linarith [(hA j).trace_nonneg, hcost j]
  have hsumA := densityIntegral_count_hasSum (integrable_count_iff.mpr hAs) hA
  have hsumB := densityIntegral_count_hasSum (integrable_count_iff.mpr hBs) hB
  exact (hsumA.sub hsumB).summable.congr (fun j => (hAB j).symm)

/-- The proof closes the actual trace-norm metric, without assuming its own
conclusion in a typeclass hypothesis. -/
theorem hermitianTC_completeSpace : CompleteSpace (HermitianTC H) := by
  apply NormedAddCommGroup.completeSpace_of_summable_imp_tendsto
  intro u hu
  exact ⟨∑' j, u j, (hermitianTC_summable_of_norm hu).hasSum.tendsto_sum_nat⟩

instance traceNormCompleteSpace : CompleteSpace (HermitianTC H) :=
  hermitianTC_completeSpace

end CVQKD.SecondSimplification


