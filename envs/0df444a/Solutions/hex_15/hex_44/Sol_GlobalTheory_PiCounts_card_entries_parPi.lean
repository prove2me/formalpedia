-- Prove2me | solution 1 for GlobalTheory.PiCounts.card_entries_parPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:28:42.301859+00:00
-- url     : https://prove2.me/submissions/8a403019-3508-4efc-817b-19463aea0293

import Mathlib
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_14.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridParamRegularCardMinusCount
import Theorems.hex_fd.hex_85.Thm_GlobalTheory_PiCounts_a_anti
import Theorems.hex_29.hex_72.Thm_GlobalTheory_PiCounts_card_tops
import Theorems.hex_9e.hex_1a.Thm_GlobalTheory_PiCounts_card_cloudHalf
import Theorems.hex_c0.hex_70.Thm_P2M_GlobalTheory_PiCounts_card_Cs__04123e270bff
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_bc.hex_9b.Thm_GlobalTheory_SignedHC_GridData_entries_lam
import Theorems.hex_18.hex_b5.Thm_GlobalTheory_SignedHC_GridData_entries_parPi
import Theorems.hex_d6.hex_50.Thm_GlobalTheory_SignedHC_GridData_mem_tops
import Theorems.hex_83.hex_80.Thm_GlobalTheory_SignedHC_GridData_n_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links Finset
open GlobalTheory.SignedHC
open GlobalTheory GlobalTheory.PiCounts
variable {G : GridData}
namespace GlobalTheory.PiCounts
theorem _root_.solution (hm : G.NearMid) (hs : 1 ≤ G.s) (hg : G.s < G.ga) {i : ℕ} (hi : i ≤ G.m) :
    (entries (G.parPi i)).card = G.rankP i := by
  have hg0 : 0 < G.ga := by omega
  have d1 : Disjoint G.tops G.cloudHalf := disjoint_left.2 fun x h1 h2 => by
    obtain ⟨l, hl, rfl⟩ := GridData.mem_tops.1 h1
    linarith [GlobalTheory.ChiGrid.cloudHalf_lt h2, a_anti (G := G) hl]
  have d2 : Disjoint (G.tops ∪ G.cloudHalf) ((Icc (G.m - i + 1) G.m).biUnion G.blockC') :=
    disjoint_left.2 fun x h1 h2 => by
      obtain ⟨u, hu, h2⟩ := mem_biUnion.1 h2
      have hu := mem_Icc.1 hu
      have b := GlobalTheory.ChiGrid.blockC'_between hm hs hg (by omega) hu.2 h2
      rcases mem_union.1 h1 with h1 | h1
      · obtain ⟨l, -, rfl⟩ := GridData.mem_tops.1 h1
        rcases lt_or_ge l u with h | h
        · linarith [GlobalTheory.ChiGrid.a_add_le (G := G) h, b.2]
        · linarith [a_anti (G := G) h, b.1]
      · linarith [GlobalTheory.ChiGrid.cloudHalf_lt h1, a_anti (G := G) hu.2, b.1]
  have := G.two_le_k
  rw [GridData.entries_parPi, GridData.entries_lam, card_union_of_disjoint d2, card_union_of_disjoint d1,
    card_tops hg0, card_cloudHalf, card_Cs' hm hs hg hi, GridData.rankP, G.n_eq]
  omega
end GlobalTheory.PiCounts
