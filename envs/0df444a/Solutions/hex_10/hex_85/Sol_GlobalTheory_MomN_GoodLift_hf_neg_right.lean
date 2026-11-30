-- Prove2me | solution 1 for GlobalTheory.MomN.GoodLift.hf_neg_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:08:50.816431+00:00
-- url     : https://prove2.me/submissions/1114d11e-df2b-4dc8-9c48-36136b6f0965

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MkLeContinuumOfDenseRange
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
import Definitions.hex_37.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmThetaOperatorInvariantOfLiftCongrOne
import Definitions.hex_1f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDualBasisOfUnimodularLatticeAtPrimeStatement
import Definitions.hex_1e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodLiftEqIdempotentLift
import Theorems.hex_36.hex_a4.Thm_GlobalTheory_MomDual_hf_smul_right
import Theorems.hex_42.hex_17.Thm_GlobalTheory_MomOne_LiftChange_hf_smul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomN Formalism.L2.Ker.JMB
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.GoodLift
open GlobalTheory.MomOne.LiftChange
variable {g : ℕ} {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomN.GoodLift
theorem _root_.solution (Hm : Matrix (Fin g) (Fin g) ℂ) (x y : Fin g → ℂ) : hf Hm x (-y) = -hf Hm x y := by
  have h := hf_smul_right Hm (-1) x y
  rw [neg_one_smul, map_neg, map_one, neg_one_mul] at h
  exact h
end GlobalTheory.MomN.GoodLift
