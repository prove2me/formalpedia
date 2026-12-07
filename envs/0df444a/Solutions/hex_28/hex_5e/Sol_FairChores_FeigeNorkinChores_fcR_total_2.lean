-- Prove2me | solution 2 for FairChores.FeigeNorkinChores.fcR_total
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:31.120004+00:00
-- url     : https://prove2.me/submissions/e58af847-207d-46a2-b319-62394fcc8a58

import Mathlib
import Definitions.hex_47.hex_64.Def_RequestProject_FeigeNorkinChores
set_option autoImplicit true
open scoped BigOperators
open FairChores
open FairChores.FeigeNorkinChores
theorem solution : (∑ j, fcR j) = 1080 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
