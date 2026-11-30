-- Prove2me | solution 1 for SPGT.S58.crst_8_5_min
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:47:01.158137+00:00
-- url     : https://prove2.me/submissions/2ce84aaf-82ed-4cbe-b54a-22bc0064853a

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

import Theorems.hex_e1.hex_a4.Thm_SPGT_S58_crst_8_5_claim2
import Theorems.hex_7f.hex_37.Thm_SPGT_S58_crst_8_5_claim3
import Theorems.hex_8c.hex_0a.Thm_SPGT_S58_crst_8_5_final

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT SPGT.S58

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hmax : IsMaximalSS J G S N)
    (hnoE : ¬ EnlargementAppearsNondeg J G)
    (hK4 : IsK4Graph J → IsNondegenerateSS J G S N)
    (happ : ∀ R, IsChoiceOfRungs J G S N R → IsAppearance J G R ∧ (IsK4Graph J → ¬ IsDegenerateApp J R))
    (F : Set V) (hFc : IsConnectedSet G F) (hFd : ∀ f ∈ F, f ∉ ssVerts J S)
    (hsat : ∀ f ∈ F, ∀ R, IsChoiceOfRungs J G S N R → ¬ Saturates J (appS R) (appN J R) {x | G.Adj f x})
    (hmin : ∀ F' ⊆ F, F' ≠ F → IsConnectedSet G F' → IsLocal J S N (attachments G F' (ssVerts J S))) :
    IsLocal J S N (attachments G F (ssVerts J S)) := by
  by_contra hX
  have h2 := crst_8_5_claim2 G hG J hJ S N hmax hnoE hK4 happ F hFc hFd hsat hmin hX
  have h3 := crst_8_5_claim3 G hG J hJ S N hmax hnoE hK4 happ F hFc hFd hsat hmin hX h2
  exact crst_8_5_final G hG J hJ S N hmax hnoE hK4 happ F hFc hFd hsat hmin hX h3
