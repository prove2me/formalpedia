-- Prove2me | solution 1 for GlobalTheory.GLm.MirSum.inPar_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:59:51.483118+00:00
-- url     : https://prove2.me/submissions/9e2e3a30-f4cd-4c49-99eb-e0e1c48a98d6

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_00.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicFunctionEqInducedDerivativeAddTailStatement
import Definitions.hex_c0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionPhiPlusInductionFromBlockUniStatement
import Definitions.hex_da.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerTailStatement
import Definitions.hex_e1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsMirabolicConjInvariantTwistedTailMeanFunStatement
import Definitions.hex_07.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicConjInvariantEqSumInducedDerivatives

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.MirSum
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.MirSum
theorem _root_.solution {n : ℕ} (M : Mt g n) : InPar 0 M := by
  intro i j hj _
  exact absurd hj (Nat.not_lt_zero _)
end GlobalTheory.GLm.MirSum
