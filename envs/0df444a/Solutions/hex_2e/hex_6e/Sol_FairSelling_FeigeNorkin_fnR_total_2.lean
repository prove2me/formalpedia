-- Prove2me | solution 2 for FairSelling.FeigeNorkin.fnR_total
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:29.046816+00:00
-- url     : https://prove2.me/submissions/28263092-6e3c-467a-a6ef-ac657813b703

import Mathlib
import Definitions.hex_32.hex_4c.Def_RequestProject_FeigeNorkin
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.FeigeNorkin
theorem solution : (∑ j, fnR j) = 108 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
