-- Prove2me | solution 2 for BKAR.Forest.ActiveExtension.consGrowth_firstActiveExtension
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:56:29.175294+00:00
-- url     : https://prove2.me/submissions/bc78dec8-1e00-4692-bd52-b09328965706

import Definitions.hex_fb.hex_c6.Def_BKAR_OrderedTerminal
import Definitions.hex_72.hex_4d.Def_BKAR_OrderedRecursion
import Theorems.hex_9f.hex_7c.Thm_BKAR_OrderedSimplexParams_tail

set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.ActiveExtension
variable {F G : Forest V} {e : Edge V} {order : List (Edge V)}
theorem solution (h : ActiveExtension F e)
    (tail : OrderedGrowth h.forest order G) :
    (h.consGrowth tail).firstActiveExtension = h := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
