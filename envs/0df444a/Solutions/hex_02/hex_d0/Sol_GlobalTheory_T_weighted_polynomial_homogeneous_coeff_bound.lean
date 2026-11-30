-- Prove2me | solution 1 for GlobalTheory.T.weighted_polynomial_homogeneous_coeff_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:10.649296+00:00
-- url     : https://prove2.me/submissions/2232f931-4a4d-4fd5-aaff-c8d8342de358

import Mathlib
import Definitions.hex_4b.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GapEqWeightSubNext
import Definitions.hex_67.hex_1a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PairRelationOfScaledRatio
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_ca.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GapEqWeightSubNextStatement
import Theorems.hex_4e.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_PB_toWt_toWtS_homogeneous_coeff_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] (N n : ℕ), ∃ Cst : ℝ, (∀ (Q : MvPolynomial (Ψ × Fin N) ℝ) (M : ℝ), Q.IsHomogeneous n → (toWt Q).IsHomogeneous n ∧ ((∀ m, |coeff m Q| ≤ M) → ∀ m, |coeff m (toWt Q)| ≤ Cst * M)) ∧ ∀ (Q : MvPolynomial (Option (Ψ × Fin N)) ℝ) (M : ℝ), Q.IsHomogeneous n → (toWtS Q).IsHomogeneous n ∧ ((∀ m, |coeff m Q| ≤ M) → ∀ m, |coeff m (toWtS Q)| ≤ Cst * M) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.toWt_toWtS_homogeneous_coeff_bound | exact GlobalTheory.CompanionTheory.Ar.PB.toWt_toWtS_homogeneous_coeff_bound | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.toWt_toWtS_homogeneous_coeff_bound <;> assumption)
end _root_.GlobalTheory.T
