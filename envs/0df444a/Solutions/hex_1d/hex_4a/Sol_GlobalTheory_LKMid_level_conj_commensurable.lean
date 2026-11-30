-- Prove2me | solution 1 for GlobalTheory.LKMid.level_conj_commensurable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:49:32.891557+00:00
-- url     : https://prove2.me/submissions/dd7e2f5b-b5ae-4f98-84e4-2b83b41e9744

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_46.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfCompactOpen
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenLevelConjCommensurable
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_19.hex_c1.Thm_GlobalTheory_RelIndexCompact_conj_map_isCompact_isOpen
import Theorems.hex_b4.hex_3f.Thm_GlobalTheory_RelIndexCompact_relIndex_ne_zero_of_compact_open


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid
namespace GlobalTheory.LKMid
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (L : G.Level) (g : G.GAf),
    Subgroup.Commensurable (L.K.toSubgroup.map (MulAut.conj g).toMonoidHom) L.K.toSubgroup := by
  intro p _ G L g
  obtain ⟨hc', ho'⟩ := GlobalTheory.RelIndexCompact.conj_map_isCompact_isOpen L.K.toSubgroup g L.compact L.K.isOpen
  exact ⟨GlobalTheory.RelIndexCompact.relIndex_ne_zero_of_compact_open L.compact ho',
    GlobalTheory.RelIndexCompact.relIndex_ne_zero_of_compact_open hc' L.K.isOpen⟩
end GlobalTheory.LKMid
