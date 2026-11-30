-- Prove2me | solution 1 for GlobalTheory.SeqCx.uniSeq_sublist_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:01:35.504772+00:00
-- url     : https://prove2.me/submissions/bcd3909b-169a-4b0d-9952-c4a54bf0f46c

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_e6.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SubClosedSplitSeqAndUniSeqWithMemIff
import Theorems.hex_4a.hex_70.Thm_GlobalTheory_SeqCx_splitSeq_sublist_closed
import Theorems.hex_70.hex_df.Thm_GlobalTheory_SeqCx_mem_uniSeq_iff_exists_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory GlobalTheory.SeqCx
namespace GlobalTheory.SeqCx
theorem _root_.solution (R : Type) [CommRing R] (n : ℕ) : SubClosed (uniSeq R n) := by
  intro w hw w' hs
  rw [mem_uniSeq_iff_exists_split] at hw ⊢
  obtain ⟨l, hl, rfl⟩ := hw
  obtain ⟨l', hl', rfl⟩ := List.sublist_map_iff.mp hs
  exact ⟨l', splitSeq_sublist_closed R n l hl l' hl', rfl⟩
end GlobalTheory.SeqCx
