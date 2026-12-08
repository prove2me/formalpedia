-- Prove2me | solution 3 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedEnumeration.digitCost_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:38:17.076572+00:00
-- url     : https://prove2.me/submissions/e0854d4f-2040-4ac9-9e6f-8d67c681220c

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Tactic
import Definitions.hex_19.hex_bf.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Enumeration
set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedEnumeration
theorem solution : digitCost 1 = 1369 := by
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
