-- Prove2me | solution 1 for GlobalTheory.T.U1_sq_mul_U1_th0_sq_eq_sgStar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:18:13.393072+00:00
-- url     : https://prove2.me/submissions/85bfb960-414c-436d-b774-7659da1e0be3

import Mathlib
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaTranslateSqEqSigmaStar
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_9c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaTranslateSqEqSigmaStarStatement
import Theorems.hex_37.hex_08.Thm_GlobalTheory_EvenTheta_IsLat_evenTheta_translate_sq_eq_sigmaStar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ Λ : AddSubgroup ℂ, IsLat Λ → ∀ t₀ : ℂ, t₀ ∉ Λ → 2 * t₀ ∈ Λ → ∀ t, t ∉ Λ → ∀ z, U1 Λ t (sgStar Λ) 0 ^ 2 * U1 Λ t (GL3Theta.th0 Λ t₀) z ^ 2 = -(U1 Λ (2 * t) (sgStar Λ) z * sgStar Λ z) + (wpF Λ t - wpF Λ t₀) * U1 Λ t (sgStar Λ) 0 ^ 2 * U1 Λ t (sgStar Λ) z ^ 2 := by
  first | exact @GlobalTheory.EvenTheta.IsLat.evenTheta_translate_sq_eq_sigmaStar | exact GlobalTheory.EvenTheta.IsLat.evenTheta_translate_sq_eq_sigmaStar | (intros; apply GlobalTheory.EvenTheta.IsLat.evenTheta_translate_sq_eq_sigmaStar <;> assumption)
end _root_.GlobalTheory.T
