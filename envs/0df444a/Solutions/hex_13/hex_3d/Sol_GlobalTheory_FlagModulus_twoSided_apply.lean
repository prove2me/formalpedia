-- Prove2me | solution 1 for GlobalTheory.FlagModulus.twoSided_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:48:44.991678+00:00
-- url     : https://prove2.me/submissions/dc3790fd-cf17-4cdf-99bd-0b0f780070e4

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_7f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetConjOnMatricesKillingIntoSubspaceStatement
import Definitions.hex_b4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagNilradicalFinrankAndAbsDetConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagModulus
variable {n : ℕ}
namespace GlobalTheory.FlagModulus
theorem _root_.solution (f g X : Matrix (Fin n) (Fin n) ℂ) : twoSided f g X = f * X * g := rfl
end GlobalTheory.FlagModulus
