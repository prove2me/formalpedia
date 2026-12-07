-- Prove2me | solution 2 for OptimalAffinity.oa2x2_determinant
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:23.577254+00:00
-- url     : https://prove2.me/submissions/65120c3d-59fb-48a1-adb2-69b7ffb3b054

module
public import Mathlib
public import Definitions.hex_45.hex_8b.Def_proofs_OptimalAffinity_Source
set_option autoImplicit true
@[expose] public section
public section
open OptimalAffinity
theorem solution : determinant oa2x2 = -1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
