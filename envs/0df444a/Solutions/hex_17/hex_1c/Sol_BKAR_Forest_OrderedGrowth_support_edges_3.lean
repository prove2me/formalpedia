-- Prove2me | solution 3 for BKAR.Forest.OrderedGrowth.support_edges
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:22:33.694054+00:00
-- url     : https://prove2.me/submissions/85cd6e54-b711-4a7f-a3de-1546ac7194b3

import Definitions.hex_99.hex_5b.Def_BKAR_OrderedExpansion
import Definitions.hex_ba.hex_ca.Def_BKAR_OrderedForest
import Theorems.hex_85.hex_af.Thm_BKAR_Forest_support_edges

set_option autoImplicit false
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.OrderedGrowth
variable {F G : Forest V} {e : Edge V} {order : List (Edge V)}
theorem solution (h : OrderedGrowth F order G) :
    h.support.edges = G.edges := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold h.support.edges; try unfold G.edges; first | rfl | ring | abel | norm_num | simp_all | grind)
