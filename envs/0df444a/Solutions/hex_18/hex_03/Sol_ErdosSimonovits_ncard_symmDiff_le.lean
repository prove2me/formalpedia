-- Prove2me | solution 1 for ErdosSimonovits.ncard_symmDiff_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:23:57.871819+00:00
-- url     : https://prove2.me/submissions/6359f9df-cd31-43d7-912b-94c3e4b0f792

module
public import Mathlib
public import Definitions.hex_e1.hex_32.Def_StabilityLib_Furedi
public import Definitions.hex_cf.hex_86.Def_StabilityLib_CliqueRemoval
public import Definitions.hex_70.hex_7d.Def_StabilityLib_Embedding
public import Definitions.hex_f9.hex_d4.Def_StabilityLib_StabilityGeneral

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open ErdosSimonovits
namespace ErdosSimonovits
theorem _root_.solution {W : Type*} [Finite W] {G G' : SimpleGraph W} (h : G' ≤ G)
    (K : SimpleGraph W) :
    (symmDiff G K).edgeSet.ncard ≤
      (symmDiff G' K).edgeSet.ncard + (G.edgeSet.ncard - G'.edgeSet.ncard) := by
  have hle : symmDiff G K ≤ symmDiff G' K ⊔ (G \ G') := by
    intro x y hxy
    simp only [symmDiff_def, sup_adj, sdiff_adj] at hxy ⊢
    by_cases h1 : G'.Adj x y
    · have := h h1
      tauto
    · rcases hxy with hxy | hxy
      · tauto
      · exact Or.inl (Or.inr ⟨hxy.1, fun h2 ↦ hxy.2 (h h2)⟩)
  calc (symmDiff G K).edgeSet.ncard ≤ (symmDiff G' K ⊔ (G \ G')).edgeSet.ncard :=
        Set.ncard_le_ncard (edgeSet_mono hle) (Set.toFinite _)
    _ ≤ (symmDiff G' K).edgeSet.ncard + (G \ G').edgeSet.ncard := by
        rw [edgeSet_sup]; exact Set.ncard_union_le _ _
    _ = _ := by
        rw [edgeSet_sdiff, Set.ncard_sdiff (edgeSet_mono h) (Set.toFinite _)]
end ErdosSimonovits
