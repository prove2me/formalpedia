-- Prove2me | solution 2 for SPGT.crst_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:10:20.478312+00:00
-- url     : https://prove2.me/submissions/1824e657-42f3-4f6f-b87e-6db47078f40f

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Theorems.hex_05.hex_62.Thm_SPGT_S58_threeConn_K4_K33
import Theorems.hex_68.hex_90.Thm_SPGT_S58_appearance_of_LK33
import Theorems.hex_ef.hex_f3.Thm_SPGT_S58_isLK33_of_covering
import Theorems.hex_73.hex_9d.Thm_SPGT_S58_enlargement_K33_not_small
import Theorems.hex_97.hex_b4.Thm_SPGT_S58_crst_5_3
import Theorems.hex_12.hex_20.Thm_SPGT_S58_crst_5_4b

open StrongPerfectGraph.Main SPGT

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hL : ContainsLK33 G) :
    IsLK33 G ∨ AppearsK4Nondegenerate G ∨ AppearsK4Nondegenerate Gᶜ ∨
      AdmitsBalancedSkewPartition G := by
  classical
  by_cases h1 : AppearsK4Nondegenerate G
  · exact Or.inr (Or.inl h1)
  by_cases h2 : AppearsK4Nondegenerate Gᶜ
  · exact Or.inr (Or.inr (Or.inl h2))
  obtain ⟨R, hR, hK⟩ := SPGT.S58.appearance_of_LK33 G hL
  have hnoE : ¬ EnlargementAppears K33 G := by
    rintro ⟨m', J', R', hE, hR'⟩
    have hsmall := SPGT.S58.enlargement_K33_not_small J' hE
    rcases SPGT.S58.crst_5_3 J' hE.1 G R' hR' with h | h | h
    · exact hsmall.2 h.1
    · exact hsmall.1 h
    · exact h1 h
  have hnoE' : ¬ EnlargementAppearsNondeg K33 G := by
    rintro ⟨m', J', R', hE, hR', -⟩
    exact hnoE ⟨m', J', R', hE, hR'⟩
  rcases SPGT.S58.crst_5_4b G hG K33 SPGT.S58.threeConn_K4_K33.2 hnoE' R hR
      (fun _ => ⟨hK, hnoE, h2⟩) with h | h | h
  · exact Or.inl (SPGT.S58.isLK33_of_covering K33 G R hR hK h)
  · exact absurd hK h.1
  · exact Or.inr (Or.inr (Or.inr h))
