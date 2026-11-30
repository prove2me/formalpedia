-- Prove2me | solution 1 for SPGT.crst_13_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:18:02.759602+00:00
-- url     : https://prove2.me/submissions/5e254cf5-e570-4fc7-b5ac-78341c7429a1

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect
import Theorems.hex_d7.hex_0c.Thm_SPGT_crst_10_6
import Theorems.hex_d0.hex_fd.Thm_SPGT_Tools_bsp_compl
import Theorems.hex_51.hex_ac.Thm_SPGT_Tools_mjoin_compl
import Theorems.hex_0f.hex_84.Thm_SPGT_Tools_isBerge_compl
import Theorems.hex_7c.hex_4d.Thm_SPGT_S13_no_nine_vertex_even_prism
import Theorems.hex_73.hex_25.Thm_SPGT_S13_appearsIn_K4_imp
import Theorems.hex_14.hex_cb.Thm_SPGT_S13_strongly_maximal_staircase_exists
import Theorems.hex_30.hex_2c.Thm_SPGT_S13_staircase_mjoin
import Theorems.hex_1a.hex_7e.Thm_StrongPerfectGraph_OddPrism_one_breaker_balanced_skew_partition
import Theorems.hex_6c.hex_eb.Thm_StrongPerfectGraph_OddPrism_two_breaker_balanced_skew_partition
import Theorems.hex_b6.hex_aa.Thm_StrongPerfectGraph_OddPrism_three_breaker_balanced_skew_partition

open StrongPerfectGraph.Main

theorem evenPrism_bridge_S1113 {V : Type*} (H : SimpleGraph V)
    (h : StrongPerfectGraph.OddPrism.ContainsEvenPrism H) : SPGT.ContainsEvenPrism H := by
  obtain ⟨p₁, p₂, p₃, ⟨hpath, hdisj, hadj⟩, e₁, e₂, e₃⟩ := h
  refine ⟨![p₁, p₂, p₃], ⟨fun i => ⟨(hpath i).1, ?_⟩, hdisj, hadj⟩, ?_⟩
  · have := (hpath i).2
    omega
  · intro i
    fin_cases i
    exacts [e₁, e₂, e₃]

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (h1 : ¬ SPGT.AppearsK4 G) (h2 : ¬ SPGT.AppearsK4 Gᶜ)
    (hP : SPGT.ContainsLongOddPrism G) :
    IsProperTwoJoin G ∨ IsProperTwoJoin Gᶜ ∨ AdmitsBalancedSkewPartition G ∨ SPGT.IsMJoin G := by
  by_cases hb : AdmitsBalancedSkewPartition G
  · exact Or.inr (Or.inr (Or.inl hb))
  by_cases hj : IsProperTwoJoin G
  · exact Or.inl hj
  by_cases hjc : IsProperTwoJoin Gᶜ
  · exact Or.inr (Or.inl hjc)
  refine Or.inr (Or.inr (Or.inr ?_))
  have hbc : ¬ AdmitsBalancedSkewPartition Gᶜ := fun h => hb ((SPGT.Tools.bsp_compl G).1 h)
  have hGc : IsBerge Gᶜ := (SPGT.Tools.isBerge_compl G).2 hG
  have h9 := SPGT.S13.no_nine_vertex_even_prism G hP
  have nd : ∀ H : SimpleGraph V, ¬ SPGT.AppearsK4 H → ¬ SPGT.AppearsK4Nondegenerate H := by
    rintro H h ⟨n, H', br, R, hs, hbip, -, he⟩
    exact h ⟨n, H', br, R, hs, hbip, he⟩
  have hepG : ¬ SPGT.ContainsEvenPrism G := by
    intro he
    rcases SPGT.crst_10_6 G hG (nd G h1) he with h | h | h
    exacts [h9.1 h, hj h, hb h]
  have hepGc : ¬ SPGT.ContainsEvenPrism Gᶜ := by
    intro he
    rcases SPGT.crst_10_6 Gᶜ hGc (nd Gᶜ h2) he with h | h | h
    exacts [h9.2 h, hjc h, hbc h]
  have key : ∀ H : SimpleGraph V, IsBerge H → ¬ SPGT.AppearsK4 H → ¬ SPGT.ContainsEvenPrism H →
      ¬ AdmitsBalancedSkewPartition H → ¬ IsProperTwoJoin H → ∀ (A C B : Set V) (r : List V),
      StrongPerfectGraph.OddPrism.IsStronglyMaximalStaircase H A C B r → SPGT.IsMJoin H := by
    intro H hH hK hE hB hJ A C B r hS
    have hK' : ¬ StrongPerfectGraph.OddPrism.AppearsIn StrongPerfectGraph.OddPrism.K4 H :=
      fun h => hK (SPGT.S13.appearsIn_K4_imp H h)
    have hE' : ¬ StrongPerfectGraph.OddPrism.ContainsEvenPrism H :=
      fun h => hE (evenPrism_bridge_S1113 H h)
    have hH' : StrongPerfectGraph.OddPrism.IsBerge H := hH
    have n1 : ¬ StrongPerfectGraph.OddPrism.HasOneBreaker H := fun h =>
      hB (StrongPerfectGraph.OddPrism.one_breaker_balanced_skew_partition H hH' hK' hE' h)
    have n2 : ¬ StrongPerfectGraph.OddPrism.HasTwoBreaker H := fun h =>
      hB (StrongPerfectGraph.OddPrism.two_breaker_balanced_skew_partition H hH' hK' hE' n1 h)
    have n3 : ¬ StrongPerfectGraph.OddPrism.HasThreeBreaker H := fun h =>
      hB (StrongPerfectGraph.OddPrism.three_breaker_balanced_skew_partition H hH' hK' hE' n1 n2 h)
    exact SPGT.S13.staircase_mjoin H hH hK' hE' n1 n2 n3 hB hJ A C B r hS
  rcases SPGT.S13.strongly_maximal_staircase_exists G hP with ⟨A, C, B, r, hS⟩ | ⟨A, C, B, r, hS⟩
  · exact key G hG h1 hepG hb hj A C B r hS
  · exact (SPGT.Tools.mjoin_compl G).1 (key Gᶜ hGc h2 hepGc hbc hjc A C B r hS)
