-- Prove2me | solution 2 for GlobalTheory.LatticeDuality.mem_int_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:20:19.843436+00:00
-- url     : https://prove2.me/submissions/2516e2f4-6c35-448a-a0b3-ab68d8eefffc

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_67.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormDiscreteValuationFieldStatement
import Definitions.hex_78.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIntegralPreimageLeSumTransposeImage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.LatticeDuality
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.LatticeDuality
theorem _root_.solution (a : L) : a ∈ Formalism.UG.intL L ↔ Valued.v a ≤ 1 := Iff.rfl
end GlobalTheory.LatticeDuality
