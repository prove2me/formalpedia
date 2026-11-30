-- Prove2me | solution 1 for GlobalTheory.SubringSeries.C_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:01:14.991896+00:00
-- url     : https://prove2.me/submissions/9aed603a-dd87-4817-a6dd-3f48d8623650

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
theorem _root_.solution {a : K} (ha : a ∈ A) : (C a : MvPowerSeries κ K) ∈ intS A κ := by
  classical
  intro n
  rw [coeff_C]
  split_ifs
  exacts [ha, A.zero_mem]
end GlobalTheory.SubringSeries
