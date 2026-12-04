-- Prove2me | solution 1 for MultiItemRev.KBundling.proposition_11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T05:58:49.341888+00:00
-- url     : https://prove2.me/submissions/9469175f-26c0-4093-b4f5-656d0effedd4

import Mathlib
import Definitions.hex_d1.hex_73.Def_MultiItemRev_Decomp_Model
import Definitions.hex_33.hex_94.Def_MultiItemRev_KSeparate_Model
import Theorems.hex_62.hex_bd.Thm_MultiItemRev_KSeparate_proposition_11

open MeasureTheory
open scoped NNReal ENNReal
namespace MultiItemRev.KBundling

theorem _root_.solution (ν ν' : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h : MultiItemRev.KSeparate.StochDominated ν ν') : MultiItemRev.Decomp.Rev1 ν ≤ MultiItemRev.Decomp.Rev1 ν' := by
  first
  | exact (MultiItemRev.KSeparate.proposition_11 ν ν' h)
  | (intros; exact (MultiItemRev.KSeparate.proposition_11 ν ν' h))
  | (apply MultiItemRev.KSeparate.proposition_11 <;> first | assumption | infer_instance)

end MultiItemRev.KBundling
