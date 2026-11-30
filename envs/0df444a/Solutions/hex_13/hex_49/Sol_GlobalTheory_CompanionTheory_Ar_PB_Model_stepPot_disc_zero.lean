-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Model.stepPot_disc_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:58:33.53868+00:00
-- url     : https://prove2.me/submissions/849ed3d1-4060-4dc0-bb70-410ba84f0791

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
import Theorems.hex_f8.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_det_head_one
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_det_head_two
import Theorems.hex_06.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_gram_signature_two_one_entry_zero_zero
import Theorems.hex_9f.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_gram_signature_two_one_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Model
open Matrix
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB.Model
theorem _root_.solution (z : ℂ) (hz : ‖z‖ < 1) :
    stepPot 2 1 0 !![1, 0; z, 1] = -(1 / 2) * Real.log (1 - ‖z‖ ^ 2) := by
  have hp : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have : stepPot 2 1 0 !![1, 0; z, 1]
      = gramLog (sigForm 2 1) 2 !![1, 0; z, 1] - gramLog (sigForm 2 1) 1 !![1, 0; z, 1] := by
    simp [stepPot]
  rw [this, gramLog, gramLog, det_head_one, det_head_two, gram_signature_two_one_entry_zero_zero, gram_signature_two_one_det, norm_neg, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg hp]
  simp
end GlobalTheory.CompanionTheory.Ar.PB.Model
