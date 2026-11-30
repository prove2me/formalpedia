-- Prove2me | solution 1 for LiCriterion.one_minus_cos_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:05:22.951716+00:00
-- url     : https://prove2.me/submissions/56b3e123-21a4-40d8-bf94-89317e57afe0

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_6a.hex_29.Def_Lc_LiCriterion_ReverseDirection
import Definitions.hex_9e.hex_a2.Def_Lc_LiCriterion_GenusOnePairedSumFormula

set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology
set_option linter.style.longFile 2300
open LiCriterion
namespace LiCriterion
theorem _root_.solution (α : ℝ) : 0 ≤ 1 - Real.cos α := by
  have h := Real.cos_le_one α
  linarith
end LiCriterion
