-- Prove2me | solution 1 for GlobalTheory.SubringSeries.mem_intS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:30:03.843801+00:00
-- url     : https://prove2.me/submissions/5f4fd111-1e72-4306-bbcf-5e3c344a94fe

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubringSeries
open MvPowerSeries Formalism.FG.InjVAux
variable {K : Type} [Field K] {κ : Type}
variable {A : Subring K}
namespace GlobalTheory.SubringSeries
theorem _root_.solution {F : MvPowerSeries κ K} : F ∈ intS A κ ↔ ∀ n, coeff n F ∈ A := Iff.rfl
end GlobalTheory.SubringSeries
