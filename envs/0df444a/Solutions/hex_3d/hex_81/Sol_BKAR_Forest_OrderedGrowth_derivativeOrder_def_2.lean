-- Prove2me | solution 2 for BKAR.Forest.OrderedGrowth.derivativeOrder_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:22:36.924704+00:00
-- url     : https://prove2.me/submissions/5f5c94ca-21bd-44c9-bba0-df9402f73577

import Definitions.hex_d3.hex_5e.Def_BKAR_OrderedParams
import Definitions.hex_ea.hex_dd.Def_BKAR_OrderedBranch
import Theorems.hex_d3.hex_a8.Thm_BKAR_EdgePath_IsSimplePath_reverse

set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.OrderedGrowth
variable {F G : Forest V} {e : Edge V} {order : List (Edge V)}
theorem solution (h : OrderedGrowth F order G) :
    h.derivativeOrder = order.reverse := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
