-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRestrictUnivEqV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:20.017706+00:00
-- url     : https://prove2.me/submissions/4b8fc15f-9764-4996-8299-cd894a42c536

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    ((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) Set.univ = mu {a : NNReal × ExcursionMarkV2 | s < a.1}) := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
  | (try unfold ExcursionMarkV2; first | omega | linarith | nlinarith | positivity | gcongr | simp_all | grind)
