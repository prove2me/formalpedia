-- Prove2me | solution 1 for StrongPerfectGraph.DoubleSplit.maximal_striation_connected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:36:40.939372+00:00
-- url     : https://prove2.me/submissions/9e666b21-3804-4741-92a2-6bdb2225c2c0

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_64.hex_1b.Def_StrongPerfectGraph_DoubleSplit_IsKnot
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation
import Theorems.hex_bb.hex_53.Thm_SPGT_S9C_striation_claim1
import Theorems.hex_8c.hex_82.Thm_SPGT_S9C_striation_claim2
import Theorems.hex_5b.hex_45.Thm_SPGT_S9C_striation_claim3
import Theorems.hex_70.hex_9b.Thm_SPGT_S9C_striation_final

open StrongPerfectGraph.DoubleSplit

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (L : Striation V) (hL : IsMaximalStriation G L)
    (F : Set V) (hFdisj : Disjoint F L.verts) (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hFloc : ∀ f ∈ F, IsLocalForStriation G L {v | v ∈ L.verts ∧ G.Adj f v}) :
    IsLocalForStriation G L (attachments G L.verts F)
  := by
  classical
  suffices key : ∀ n : ℕ, ∀ F : Set V, F.ncard = n → Disjoint F L.verts →
      StrongPerfectGraph.Main.IsConnectedSet G F →
      (∀ f ∈ F, IsLocalForStriation G L {v | v ∈ L.verts ∧ G.Adj f v}) →
      IsLocalForStriation G L (attachments G L.verts F) from key _ F rfl hFdisj hFconn hFloc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hn hd hc hl
    by_contra hnl
    have hmin : ∀ F' : Set V, F' ⊂ F → StrongPerfectGraph.Main.IsConnectedSet G F' →
        IsLocalForStriation G L (attachments G L.verts F') := by
      intro F' hF' hc'
      exact ih _ (hn ▸ Set.ncard_lt_ncard hF' (Set.toFinite _)) F' rfl
        (hd.mono_left hF'.subset) hc' (fun f hf => hl f (hF'.subset hf))
    have h1 := SPGT.S9C.striation_claim1 G hG hEnl hOv L hL F hd hc hl hnl hmin
    have h2 := SPGT.S9C.striation_claim2 G hG hEnl hOv L hL F hd hc hl hnl hmin
    have h3 := SPGT.S9C.striation_claim3 G hG hEnl hOv L hL F hd hc hl hnl hmin h1 h2
    exact SPGT.S9C.striation_final G hG hEnl hOv L hL F hd hc hl hnl hmin h1 h2 h3
