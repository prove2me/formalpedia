-- Prove2me | solution 3 for ThreeSum.WeightedEnumeration.digitCost_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:38:15.564088+00:00
-- url     : https://prove2.me/submissions/bb868c0b-a287-4e4e-a9cf-e49b2b2e021e

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Tactic
import Definitions.hex_22.hex_14.Def_Submission_Weighted_Enumeration
set_option autoImplicit false
open ThreeSum ThreeSum.WeightedEnumeration
theorem solution : digitCost 1 = 512 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold digitCost; first | rfl | simp_all | ring | omega | grind | aesop)
