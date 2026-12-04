-- Prove2me | solution 1 for GlobalTheory.T.summable_height_pow_of_polynomial_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:08:15.228509+00:00
-- url     : https://prove2.me/submissions/3a4c223a-5f7c-4df7-900e-6d76f8c5ee00

import Mathlib
import Definitions.hex_5e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableHeightPowOfPolynomialCount
import Mathlib
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Definitions.hex_e6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbBar
import Definitions.hex_c6.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableHeightPowOfPolynomialCountStatement
import Theorems.hex_3f.hex_14.Thm_GlobalTheory_CompanionTheory_GodementH_summable_rpow_neg_of_polynomial_count


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
open GlobalTheory.CompanionTheory.GodementH
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Q : Type) (h : Q → ℝ), (∀ q, 1 ≤ h q) → ∀ (C : ℝ) (c : ℕ),
    (∀ T : ℝ, 1 ≤ T → {q | h q ≤ T}.Finite ∧ (Set.ncard {q | h q ≤ T} : ℝ) ≤ C * T ^ c) → ∀ s : ℝ, (c : ℝ) < s →
    Summable fun q => h q ^ (-s) := by
  first | exact @GlobalTheory.CompanionTheory.GodementH.summable_rpow_neg_of_polynomial_count | exact GlobalTheory.CompanionTheory.GodementH.summable_rpow_neg_of_polynomial_count | (intros; apply GlobalTheory.CompanionTheory.GodementH.summable_rpow_neg_of_polynomial_count <;> assumption)
end _root_.GlobalTheory.T
