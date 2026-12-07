-- Prove2me | solution 2 for BKAR.Forest.OrderedGrowth.support_edges
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:31:49.862591+00:00
-- url     : https://prove2.me/submissions/19439031-33c4-4399-bd34-45d30f1a5932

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
