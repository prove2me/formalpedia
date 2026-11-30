-- Prove2me | solution 1 for SPGT.S58.crst_8_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:36:41.404317+00:00
-- url     : https://prove2.me/submissions/5c6c5f43-07a9-41ed-b746-cfbb8a4e12c2

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Theorems.hex_97.hex_83.Thm_SPGT_S58_choice_is_appearance
import Theorems.hex_56.hex_e6.Thm_SPGT_S58_lemma_8_4
import Theorems.hex_1e.hex_80.Thm_SPGT_S58_crst_8_5_min
import Theorems.hex_33.hex_b8.Thm_SPGT_S58_crst_8_3

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S58

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hmax : IsMaximalSS J G S N)
    (hnoE : ¬ EnlargementAppearsNondeg J G)
    (hK4 : IsK4Graph J →
      IsNondegenerateSS J G S N ∧ ¬ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R')
    (F : Set V) (hFc : IsConnectedSet G F) (hFd : ∀ f ∈ F, f ∉ ssVerts J S)
    (hnm : ∀ f ∈ F, ¬ IsMajor J G S N f) :
    IsLocal J S N (attachments G F (ssVerts J S)) := by
  have hS := hmax.1
  have happ : ∀ R, IsChoiceOfRungs J G S N R →
      IsAppearance J G R ∧ (IsK4Graph J → ¬ IsDegenerateApp J R) := fun R hR =>
    ⟨choice_is_appearance G hG J hJ S N hS R hR,
      fun hk => (crst_8_3 G hG J hJ S N hS (hK4 hk).1 (hK4 hk).2 R hR).2⟩
  have hsatAll : ∀ f, f ∉ ssVerts J S → ¬ IsMajor J G S N f → ∀ R, IsChoiceOfRungs J G S N R →
      ¬ Saturates J (appS R) (appN J R) {x | G.Adj f x} := by
    intro f hf hnmf R hR hsat
    rcases lemma_8_4 G hG J hJ S N hS (fun hk => (hK4 hk).1) f hf R hR hsat with h | h | ⟨hk, h⟩
    · exact hnmf ⟨hf, h⟩
    · exact hnoE h
    · exact (hK4 hk).2 h
  by_contra hX
  classical
  have hex : ∃ n, ∃ F' ⊆ F, IsConnectedSet G F' ∧
      ¬ IsLocal J S N (attachments G F' (ssVerts J S)) ∧ F'.ncard = n :=
    ⟨F.ncard, F, subset_rfl, hFc, hX, rfl⟩
  obtain ⟨F0, hF0F, hF0c, hF0X, hF0n⟩ := Nat.find_spec hex
  apply hF0X
  refine crst_8_5_min G hG J hJ S N hmax hnoE (fun hk => (hK4 hk).1) happ F0 hF0c
    (fun f hf => hFd f (hF0F hf)) (fun f hf => hsatAll f (hFd f (hF0F hf)) (hnm f (hF0F hf))) ?_
  intro F' hF' hne hF'c
  by_contra hl
  have hlt : F'.ncard < F0.ncard :=
    Set.ncard_lt_ncard (lt_of_le_of_ne hF' hne) (Set.toFinite _)
  rw [hF0n] at hlt
  exact Nat.find_min hex hlt ⟨F', hF'.trans hF0F, hF'c, hl, rfl⟩
