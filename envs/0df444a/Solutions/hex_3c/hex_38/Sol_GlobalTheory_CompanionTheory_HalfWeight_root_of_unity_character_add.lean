-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeight.root_of_unity_character_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:48.914353+00:00
-- url     : https://prove2.me/submissions/d258fee2-2485-4e54-966a-ff1409d174f1

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_90.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootOfUnityCharacterPeriodic
import Theorems.hex_13.hex_42.Thm_GlobalTheory_CompanionTheory_HalfWeight_ee_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight
open Finset
namespace GlobalTheory.CompanionTheory.HalfWeight
theorem _root_.solution (d : ℕ) (m k : ℤ) : e1 d (m + k) = e1 d m * e1 d k := by
  unfold e1
  rw [← ee_add]
  push_cast
  ring_nf
end GlobalTheory.CompanionTheory.HalfWeight
