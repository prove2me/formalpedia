-- Prove2me | solution 1 for SPGT.S58.crst_6_1b
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:30:12.09543+00:00
-- url     : https://prove2.me/submissions/5bf49c34-d499-4939-b8ac-fff1d64ab647
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

import Theorems.hex_7c.hex_a3.Thm_SPGT_S58_lemma_6_1_minimal

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

open SPGT.S58

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (Y : Set V)
    (hY : IsConnectedSet Gᶜ Y) (hYm : ∀ y ∈ Y, IsMajor J G (appS R) (appN J R) y)
    (hX : ¬ Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Y}) :
    ((IsK33Graph J ∨ IsK4Graph J) ∧ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R') ∨
    (IsK33Graph J ∧ IsDegenerateApp J R ∧ (EnlargementAppears J G ∨ EnlargementAppears J Gᶜ)) ∨
    ((IsK33Graph J ∨ IsK4Graph J) ∧ IsDegenerateApp J R ∧ AppearsK4Nondegenerate Gᶜ) ∨
    (IsK4Graph J ∧ (appVerts J R).ncard = 8) ∨
    (IsK4Graph J ∧ IsDegenerateApp J R ∧
      ∃ w₁ w₂ w₃ w₄ : W, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄ ∧
      ∃ ea eb ec ed p q r s : V,
        R w₁ w₂ = [ea] ∧ R w₂ w₃ = [eb] ∧ R w₃ w₄ = [ec] ∧ R w₄ w₁ = [ed] ∧
        (R w₂ w₄).head? = some p ∧ (R w₃ w₁).head? = some q ∧
        (R w₄ w₂).head? = some r ∧ (R w₁ w₃).head? = some s ∧
        ∃ y ∈ Y, ∃ y' ∈ Y, y ≠ y' ∧ ¬ G.Adj y y' ∧
          G.Adj y ea ∧ G.Adj y eb ∧ G.Adj y ed ∧ G.Adj y q ∧ G.Adj y r ∧
          (∀ x ∈ appVerts J R, G.Adj y x →
            x = ea ∨ x = eb ∨ x = ec ∨ x = ed ∨ x = q ∨ x = r) ∧
          G.Adj y' eb ∧ G.Adj y' ec ∧ G.Adj y' ed ∧ G.Adj y' p ∧ G.Adj y' s ∧
          (∀ x ∈ appVerts J R, G.Adj y' x →
            x = ea ∨ x = eb ∨ x = ec ∨ x = ed ∨ x = p ∨ x = s)) := by
  classical
  induction hn : Y.ncard using Nat.strong_induction_on generalizing Y with
  | _ n ih =>
  by_cases hm : ∀ Z : Set V, Z ⊆ Y → Z ≠ Y → IsConnectedSet Gᶜ Z →
      Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Z}
  · exact SPGT.S58.lemma_6_1_minimal G hG J hJ R hR Y hY hYm hX hm
  · push Not at hm
    obtain ⟨Z, hZY, hZne, hZc, hZs⟩ := hm
    have hlt : Z.ncard < Y.ncard := Set.ncard_lt_ncard (HasSubset.Subset.ssubset_of_ne hZY hZne)
    have h := ih Z.ncard (hn ▸ hlt) Z hZc (fun y hy => hYm y (hZY hy)) hZs rfl
    refine h.imp id (Or.imp id (Or.imp id (Or.imp id ?_)))
    rintro ⟨hK, hD, w₁, w₂, w₃, w₄, h12, h13, h14, h23, h24, h34, ea, eb, ec, ed, p, q, r, s,
      e1, e2, e3, e4, e5, e6, e7, e8, y, hy, y', hy', rest⟩
    exact ⟨hK, hD, w₁, w₂, w₃, w₄, h12, h13, h14, h23, h24, h34, ea, eb, ec, ed, p, q, r, s,
      e1, e2, e3, e4, e5, e6, e7, e8, y, hZY hy, y', hZY hy', rest⟩
