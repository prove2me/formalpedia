-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.tailMemIffLtV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:45:48.805487+00:00
-- url     : https://prove2.me/submissions/7547dd6f-163a-44a8-b47f-30d92133838a

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution (s : NNReal) (a : NNReal × ExcursionMarkV2) : (a ∈ ({a : NNReal × ExcursionMarkV2 | s < a.1} : Set (NNReal × ExcursionMarkV2))) ↔ s < a.1 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold ExcursionMarkV2; first | tauto | simp_all | grind | aesop)
