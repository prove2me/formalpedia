-- Prove2me | solution 1 for GlobalTheory.ThetaSplit.mulBy_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:05:57.010469+00:00
-- url     : https://prove2.me/submissions/295cffa2-6a3b-4be6-b865-16b14db7cc91

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_66.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaPointsIntegralNormConjugateLawsStatement
import Definitions.hex_c0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_CoeffSubstInvMemOfTwoLeOrder
import Definitions.hex_dd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaValuesVanishAtOddSplitPrime
import Theorems.hex_ca.hex_26.Thm_GlobalTheory_ThetaSplit_subst_zero
import Theorems.hex_9c.hex_7c.Thm_Formalism_L2_Th1_C_FormalGroupJetIntegrality_subst_zero
import Theorems.hex_d0.hex_ab.Thm_Formalism_L2_Th1_D_TorusDerivation_subst_zero
import Theorems.hex_b4.hex_4e.Thm_GlobalTheory_CMEndo_subst_zero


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
open GlobalTheory GlobalTheory.ThetaSplit
variable {p : ℕ} [Fact p.Prime] (g : GL3Theta.G1 p) {σ : Type*}
namespace GlobalTheory.ThetaSplit
theorem _root_.solution (h : g.Ok) (a : MvPowerSeries σ ℂ_[p]) : g.mulBy 0 a = 0 := by
  rw [GL3Theta.G1.mulBy, map_zero, zero_mul, GL3Theta.G1.pt, subst_zero h.2.2.1]
end GlobalTheory.ThetaSplit
