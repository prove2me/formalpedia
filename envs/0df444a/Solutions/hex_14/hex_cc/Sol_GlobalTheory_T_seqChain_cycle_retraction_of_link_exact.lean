-- Prove2me | solution 1 for GlobalTheory.T.seqChain_cycle_retraction_of_link_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:31:37.375463+00:00
-- url     : https://prove2.me/submissions/bef5558f-1943-481e-bdfb-7be612cf1767

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_f4.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainBoundaryPrefixChain
import Definitions.hex_2a.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqChainCycleRetractionOfLinkExact
import Theorems.hex_51.hex_66.Thm_P2M_GlobalTheory_SeqCx_mapDomain_prepend_apply__73d9c140f418
import Theorems.hex_e0.hex_59.Thm_GlobalTheory_SeqCx_bd_mem_supported_of_eraseIdx
import Theorems.hex_ac.hex_bb.Thm_GlobalTheory_SeqCx_mapDomain_mem_supported_of_maps
import Theorems.hex_a1.hex_80.Thm_GlobalTheory_SeqCx_prepend_part_mem_supported
import Theorems.hex_78.hex_29.Thm_GlobalTheory_SeqCx_drop_eraseIdx_sublist_drop
import Theorems.hex_9a.hex_58.Thm_GlobalTheory_SeqCx_retract_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open Classical
open GlobalTheory.SeqCx Matrix
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V : Type) (F : Set (List V)) (S : Set V), SubClosed F → ∀ (p k : ℕ), (∀ τ ∈ F, ∀ x, τ.getLast? = some x → x ∉ S → τ.length = k + 1 → τ.length ≤ p → ExactAt (linkIn F S τ) (p - τ.length)) → ∀ c ∈ chains {l ∈ F | ∀ y ∈ l.drop (k + 1), y ∈ S} p, bd V c = 0 → ∃ b ∈ chains F (p + 1), c - bd V b ∈ chains {l ∈ F | ∀ y ∈ l.drop k, y ∈ S} p := by
  first
  | exact @GlobalTheory.SeqCx.retract_step
  | exact @GlobalTheory.SeqCx.drop_eraseIdx_sublist_drop
  | exact @GlobalTheory.SeqCx.prepend_part_mem_supported
  | exact @GlobalTheory.SeqCx.mapDomain_mem_supported_of_maps
  | exact @GlobalTheory.SeqCx.bd_mem_supported_of_eraseIdx
  | exact @GlobalTheory.SeqCx.mapDomain_prepend_apply'
end _root_.GlobalTheory.T
