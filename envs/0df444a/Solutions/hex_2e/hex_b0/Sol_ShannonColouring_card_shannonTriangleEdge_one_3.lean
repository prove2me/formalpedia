-- Prove2me | solution 3 for ShannonColouring.card_shannonTriangleEdge_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:39:53.440458+00:00
-- url     : https://prove2.me/submissions/6925e31c-f5f9-49c1-87a5-eacebcaace6d

module
public import Definitions.hex_b9.hex_ac.Def_ShannonColouring_Shannon
public import Definitions.hex_85.hex_93.Def_ShannonColouring_Sharp
public import Definitions.hex_4a.hex_af.Def_ShannonColouring_Sanity
set_option autoImplicit true
@[expose] public section
public section
open ShannonColouring
theorem solution : Fintype.card (ShannonTriangleEdge 1) = 1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Fintype.card; try unfold ShannonTriangleEdge; first | rfl | simp_all | ring | omega | grind | aesop)
