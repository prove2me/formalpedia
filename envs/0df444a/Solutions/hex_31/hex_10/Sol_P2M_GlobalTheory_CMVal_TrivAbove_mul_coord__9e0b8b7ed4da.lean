-- Prove2me | solution 1 for P2M_GlobalTheory_CMVal_TrivAbove_mul_coord__9e0b8b7ed4da
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:48:44.122635+00:00
-- url     : https://prove2.me/submissions/dc748a5f-7f49-4f3c-978f-ba70206a3e11

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_19.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewiseStatement
import Definitions.hex_7b.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteOrderValuation_WeakApprox
import Definitions.hex_b2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepTrivialAbove

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.TrivAbove
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CMVal.TrivAbove
theorem _root_.solution (x y : Af E) (w : HeightOneSpectrum (𝓞 E)) : (x * y) w = x w * y w := rfl
end GlobalTheory.CMVal.TrivAbove
