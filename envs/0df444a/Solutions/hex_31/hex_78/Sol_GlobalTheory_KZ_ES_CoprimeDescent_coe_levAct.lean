-- Prove2me | solution 1 for GlobalTheory.KZ.ES.CoprimeDescent.coe_levAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T14:48:53.788705+00:00
-- url     : https://prove2.me/submissions/3e1220e9-ea2e-4d4d-b124-b3d399ff09d0

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_85.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialLinearGroupIntMapZmodSurjective
import Definitions.hex_69.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitOfCocycleRightActionCharZero
import Definitions.hex_7f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomToKernelSqCentralExtensionSlTwoZModStatement
import Definitions.hex_4a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JTranslatesLevelAndScalarModStatement
import Definitions.hex_f9.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassInvariantDescentCoprimeLevelModPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.CoprimeDescent
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.ES.CoprimeDescent
theorem _root_.solution (X : Tower Ω ε) (M : ℕ) (γ : SL(2, ℤ)) (a : levSub X M) :
    (levAct X M γ a : X.K) = X.sl (ofSL γ) a := rfl
end GlobalTheory.KZ.ES.CoprimeDescent
