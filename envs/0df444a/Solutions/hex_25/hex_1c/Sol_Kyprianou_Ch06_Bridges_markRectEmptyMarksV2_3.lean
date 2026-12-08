-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.markRectEmptyMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:55:31.904608+00:00
-- url     : https://prove2.me/submissions/9042cea5-2471-46c8-a512-014a431be34a

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    (s : Set NNReal) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ s ∧ a.2 ∈ (∅ : Set ExcursionMarkV2)} = ∅ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ExcursionMarkV2; first | rfl | ring | abel | norm_num | simp_all | grind)
