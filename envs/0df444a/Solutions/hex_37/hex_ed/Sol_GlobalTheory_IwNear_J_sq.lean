-- Prove2me | solution 1 for GlobalTheory.IwNear.J_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:52:07.444446+00:00
-- url     : https://prove2.me/submissions/e66189ed-6216-4930-9707-52580df019f0

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_95.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagRadicalLowersLeviKeepsStatement
import Definitions.hex_74.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceLoweringMulKeepingIsotropicFlagStatement
import Definitions.hex_ca.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaFactorsNearOneGivenCompactFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
open GlobalTheory GlobalTheory.IwNear
open GlobalTheory.FlagLeviGroup
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.IwNear
theorem _root_.solution : Formalism.REAL.Jm ε * Formalism.REAL.Jm ε = 1 := by
  unfold Formalism.REAL.Jm
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  split_ifs <;> norm_num
end GlobalTheory.IwNear
