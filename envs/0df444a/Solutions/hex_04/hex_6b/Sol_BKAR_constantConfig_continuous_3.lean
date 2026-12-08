-- Prove2me | solution 3 for BKAR.constantConfig_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:15.045319+00:00
-- url     : https://prove2.me/submissions/cb37e719-13aa-4df3-800f-1550dc4455a4

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_e1.hex_e9.Def_BKAR_PartialDeriv
import Definitions.hex_82.hex_9e.Def_BKAR_Smoothness
set_option autoImplicit false
open scoped ContDiff
open BKAR
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem solution :
    Continuous (constantConfig (V := V)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
