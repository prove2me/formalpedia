-- Prove2me | solution 2 for BKAR.Forest.ActiveExtension.consGrowth_tailGrowth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:07:15.150996+00:00
-- url     : https://prove2.me/submissions/a7e840d5-7d28-408c-a689-585fbca79012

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
    (h.consGrowth tail).tailGrowth = tail := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
