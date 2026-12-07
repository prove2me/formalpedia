-- Prove2me | solution 2 for GlobalTheory.SubringSeries.mem_intS
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:38:16.830404+00:00
-- url     : https://prove2.me/submissions/b9ff687c-baf7-4512-aabc-3f2f01506947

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
theorem solution {F : MvPowerSeries κ K} : F ∈ intS A κ ↔ ∀ n, coeff n F ∈ A := by 
  exact Iff.rfl
