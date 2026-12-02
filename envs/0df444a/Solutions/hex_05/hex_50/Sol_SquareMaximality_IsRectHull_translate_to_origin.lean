-- Prove2me | solution 1 for SquareMaximality.IsRectHull.translate_to_origin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:02:24.036401+00:00
-- url     : https://prove2.me/submissions/591e3fd2-8f63-4e82-a6d4-f4b1f84fe0e8

import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj


attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
namespace IsRectHull
theorem _root_.solution
    {S : Finset Point} {a b : ℤ} {r s : ℕ}
    (hHull : IsRectHull S a b r s) :
    IsRectHull (translateFinset (-a) (-b) S) 0 0 r s := by
  rcases hHull with
    ⟨hr, hs, hsub, hleft, hright, hbottom, htop⟩
  refine ⟨hr, hs, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [translateFinset, Finset.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hqRect := hsub hq
    simp [rectangle, pointTranslation] at hqRect ⊢
    omega
  · obtain ⟨p, hp, hpa⟩ := hleft
    refine ⟨pointTranslation (-a) (-b) p,
      (mem_translateFinset (-a) (-b) S p).2 hp, ?_⟩
    simp [pointTranslation, hpa]
  · obtain ⟨p, hp, hpa⟩ := hright
    refine ⟨pointTranslation (-a) (-b) p,
      (mem_translateFinset (-a) (-b) S p).2 hp, ?_⟩
    simp [pointTranslation]
    omega
  · obtain ⟨p, hp, hpb⟩ := hbottom
    refine ⟨pointTranslation (-a) (-b) p,
      (mem_translateFinset (-a) (-b) S p).2 hp, ?_⟩
    simp [pointTranslation, hpb]
  · obtain ⟨p, hp, hpb⟩ := htop
    refine ⟨pointTranslation (-a) (-b) p,
      (mem_translateFinset (-a) (-b) S p).2 hp, ?_⟩
    simp [pointTranslation]
    omega
end IsRectHull
end SquareMaximality
