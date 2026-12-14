-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailShiftTailSubsetPosFiberV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:37:39.934075+00:00
-- url     : https://prove2.me/submissions/3252f056-e21e-42d5-8978-829a4bec661b

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
set_option maxHeartbeats 120000
theorem solution
    (s : NNReal) :
    ({a : NNReal × ExcursionMarkV2 | s < a.1} ⊆ (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' {b : NNReal × ExcursionMarkV2 | 0 < b.1}) := by
  try intros
  first | positivity | exact mul_self_nonneg _ | exact sq_nonneg _ | norm_num | omega | linarith | exact le_rfl | exact bot_le | simp_all
