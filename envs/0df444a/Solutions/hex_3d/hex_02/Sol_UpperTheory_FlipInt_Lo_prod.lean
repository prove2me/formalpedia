-- Prove2me | solution 1 for UpperTheory.FlipInt.Lo_prod
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:24:09.969152+00:00
-- url     : https://prove2.me/submissions/8a204361-707a-448e-a5cb-ef6524228014

import Mathlib
import Definitions.hex_cf.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OmAUnipFourierInv
import Definitions.hex_5d.hex_d6.Def_Development_AutomorphicArithmetic_DivisorFrames_IntegralMemAddSubgroupOfRamifiedTwistedInvariant
import Definitions.hex_97.hex_99.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsMemKOEqStdFrameMulOfIsPrimFrame
import Definitions.hex_f5.hex_67.Def_Development_AutomorphicArithmetic_DivisorFrames_IsIntegralUnitCharOfConductorLe
import Definitions.hex_05.hex_ee.Def_Development_AutomorphicArithmetic_DivisorFrames_HaarVolSelfEqOneOfOpenSubgroupLeKO
import Definitions.hex_a7.hex_21.Def_Development_AutomorphicArithmetic_DivisorFrames_FourierSumBlockTransposeInvEq
import Definitions.hex_04.hex_e2.Def_Development_AutomorphicArithmetic_DivisorFrames_NuDetMulSliceBBlockAction
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Definitions.hex_6f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitThetaGridIsAdmissibleFlipTensorStatement
import Definitions.hex_6a.hex_67.Def_Development_AutomorphicArithmetic_LocalEmbeddings_FlipInt
import Theorems.hex_f5.hex_fe.Thm_UpperTheory_FlipInt_Lo_mul
import Theorems.hex_29.hex_c5.Thm_UpperTheory_FlipInt_Lo_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL Formalism.DoubleCosetMeasures.instMeasMat
noncomputable section
open UpperTheory UpperTheory.FlipInt
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
theorem solution {q a : ℕ} {ι : Type} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, f i ∈ Lo q a) :
    ∏ i ∈ s, f i ∈ Lo q (s.card * a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lo_zero isIntegral_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
    exact Lo_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
