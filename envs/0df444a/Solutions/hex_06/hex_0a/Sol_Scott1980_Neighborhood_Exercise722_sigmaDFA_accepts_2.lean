-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise722.sigmaDFA_accepts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:13:57.126606+00:00
-- url     : https://prove2.me/submissions/0e9b31bd-f9be-460a-a761-3033269bb689

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option
import Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
theorem solution : sigmaDFA.accepts = Set.univ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
