-- Prove2me | solution 1 for GlobalTheory.SiegelOpen.isSymm_tauU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:35:29.260029+00:00
-- url     : https://prove2.me/submissions/42bbb753-6c50-4bf6-9bc9-0a87ac22ba7b

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_91.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnected

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SiegelOpen
open GlobalTheory
namespace GlobalTheory.SiegelOpen
theorem _root_.solution {g : ℕ} (s : symMat g) : (tauU s).IsSymm := by
  ext i j
  simp only [tauU, transpose_apply, of_apply]
  exact s.2 j i
end GlobalTheory.SiegelOpen
