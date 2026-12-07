-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise114.ns_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:04.247323+00:00
-- url     : https://prove2.me/submissions/1f090c7e-9aa3-4759-8462-6a0f8d5a8ff2

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
import Definitions.hex_8b.hex_09.Def_Scott1980_Neighborhood_Exercise114
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise114
open Scott1980.Neighborhood NeighborhoodSystem
theorem solution {X : Set ℕ} : neighborhoodSystem.mem X ↔ mem X := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
