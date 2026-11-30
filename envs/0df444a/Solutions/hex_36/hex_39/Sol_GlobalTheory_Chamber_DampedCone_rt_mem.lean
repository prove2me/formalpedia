-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.rt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:32:40.305624+00:00
-- url     : https://prove2.me/submissions/2db93228-c94c-46e1-937b-7583a5901e70

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
import Theorems.hex_6d.hex_12.Thm_GlobalTheory_Chamber_DampedCone_wt_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution {P : Finset (SV k)} {u : SV k} (hu : u ∈ P) : rt P u ∈ aP P := wt_mem (erase_subset _ _) hu
end GlobalTheory.Chamber.DampedCone
