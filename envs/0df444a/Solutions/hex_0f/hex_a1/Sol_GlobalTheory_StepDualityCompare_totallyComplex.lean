-- Prove2me | solution 1 for GlobalTheory.StepDualityCompare.totallyComplex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:16:41.261842+00:00
-- url     : https://prove2.me/submissions/67448ab0-e42e-43af-a783-f0ec0770ff87

import Mathlib
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SaturatedDuality
import Definitions.hex_f9.hex_10.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SaturatedPerpDuality
import Definitions.hex_93.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FgOfHtNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.StepDualityCompare
open Formalism.MainNotions.S GlobalTheory.Count
namespace GlobalTheory.StepDualityCompare
theorem _root_.solution (I : AutInst) : IsTotallyComplex I.E := I.cm.cmUnram.1
end GlobalTheory.StepDualityCompare
