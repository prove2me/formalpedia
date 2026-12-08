-- Prove2me | solution 3 for PaperI.Sanity.star_card_edgeFinset
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:39.000775+00:00
-- url     : https://prove2.me/submissions/9cddc4d2-82ec-4949-89dc-dd6e9d08109b

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
theorem solution : star.edgeFinset.card = 3 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold star.edgeFinset.card; first | rfl | omega | ring | norm_num | simp_all | grind)
