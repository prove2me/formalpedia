-- Prove2me | solution 1 for GlobalTheory.ThetaParam.integral_of_simeq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:47:08.802514+00:00
-- url     : https://prove2.me/submissions/4a9a35a9-9202-4ce4-8928-248194c3bf94

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_2c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormJetExpNegMulLe
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_d3.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationCompEqCocycleMul
import Theorems.hex_9b.hex_9b.Thm_GlobalTheory_ThetaParam_integral_of_mul_eq_one
import Theorems.hex_11.hex_d4.Thm_GlobalTheory_ThetaParam_expMv_eq
import Theorems.hex_2f.hex_67.Thm_GlobalTheory_ThetaParam_logMv_eq
import Theorems.hex_04.hex_9e.Thm_GlobalTheory_ThetaParam_constantCoeff_expPS
import Theorems.hex_e4.hex_5a.Thm_GlobalTheory_ThetaParam_exp_neg_log_mul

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
theorem _root_.solution (F : PowerSeries ℂ_[p]) (hF : constantCoeff F = 1)
    (h : GL3Theta.Simeq (-GL3Theta.logMv F : MvPowerSeries Unit ℂ_[p]) 0) : IntegralMv F := by
  have h2 := h.2
  rw [sub_zero, logMv_eq F hF] at h2
  have h3 : IntegralMv (expPS (-logOf F)) := by rw [← expMv_eq]; exact h2
  refine integral_of_mul_eq_one h3 (constantCoeff_expPS _) (exp_neg_log_mul F hF)
end GlobalTheory.ThetaParam
