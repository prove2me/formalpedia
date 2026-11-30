-- Prove2me | solution 1 for GlobalTheory.ThetaParam.cocy_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:49:59.776176+00:00
-- url     : https://prove2.me/submissions/fc26d380-f88a-4292-9508-0f1afb13e3ca

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_2c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormJetExpNegMulLe
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_d3.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationCompEqCocycleMul
import Theorems.hex_e3.hex_bc.Thm_GlobalTheory_ThetaParam_cocy_pow
import Theorems.hex_c5.hex_ec.Thm_GlobalTheory_ThetaParam_cocy_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaParam
open PowerSeries
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.ThetaParam
theorem _root_.solution {Λ : AddSubgroup ℂ} {G : ℂ → ℂ} (hG : ∃ z, G z ≠ 0)
    (h : ∀ ω ∈ Λ, ∀ z, U1 Λ ω G z = (if ω / 2 ∈ Λ then 1 else -1) * G z)
    {a b : ℂ} {m n : ℕ} (ha : (m : ℂ) * a ∈ Λ) (hb : (n : ℂ) * b ∈ Λ) :
    cocy Λ a b ^ (m * n * 2) = 1 := by
  rw [pow_mul, ← cocy_pow, cocy_sq hG h ha hb]
end GlobalTheory.ThetaParam
