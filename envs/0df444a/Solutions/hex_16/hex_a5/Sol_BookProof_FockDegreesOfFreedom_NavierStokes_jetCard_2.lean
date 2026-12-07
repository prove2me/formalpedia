-- Prove2me | solution 2 for BookProof.FockDegreesOfFreedom.NavierStokes.jetCard
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:38.655233+00:00
-- url     : https://prove2.me/submissions/b30785df-8eca-40ce-8340-91aa1aaa875c

-- Generated from ChapterFockDegreesOfFreedom.lean — theorem BookProof.FockDegreesOfFreedom.NavierStokes.jetCard
import Mathlib
import Definitions.hex_2e.hex_6b.Def_ChapterFockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom.NavierStokes



open Fintype
theorem solution : Fintype.card Jet = 33 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
