-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.survivalOfRealExpFiniteV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:14:06.385508+00:00
-- url     : https://prove2.me/submissions/7e067754-8887-4dce-b6b9-fd1a008bd583

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06
theorem solution
    (q t : Real) :
    ENNReal.ofReal (Real.exp (-q * t)) < ⊤ := by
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
  | (try unfold ENNReal.ofReal; try unfold Real.exp; first | omega | linarith | nlinarith | positivity | gcongr | simp_all | grind)
