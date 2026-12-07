-- Prove2me | solution 3 for Scott1980.Neighborhood.Exercise722.sigmaDFA_accepts_denote
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:14:07.405486+00:00
-- url     : https://prove2.me/submissions/3912f465-da5e-4be8-84cd-f7e72139489a

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option
import Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
theorem solution : sigmaDFA.accepts = denote .sigma := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
