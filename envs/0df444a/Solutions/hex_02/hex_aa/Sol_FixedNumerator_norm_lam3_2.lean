-- Prove2me | solution 2 for FixedNumerator.norm_lam3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:14.170965+00:00
-- url     : https://prove2.me/submissions/aaef95ad-0241-4785-86e4-1d0179b82217

module
public import Definitions.hex_43.hex_cc.Def_FixedNumerator_Local
public import Definitions.hex_12.hex_28.Def_FixedNumerator_Split
set_option autoImplicit true
@[expose] public section
public section
open Complex Finset
open FixedNumerator
theorem solution : lam3.norm = 8 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
