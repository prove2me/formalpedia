-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailShiftMemV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:16:37.506017+00:00
-- url     : https://prove2.me/submissions/73640c50-8768-47b9-92d5-39ada12572d1

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
set_option autoImplicit false
open scoped NNReal
open Kyprianou.Ch06
theorem solution (s : NNReal) (a : NNReal × Kyprianou.Ch06.ExcursionMarkV2) (h : s < a.1) : s ≤ a.1 := by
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
