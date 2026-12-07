-- Prove2me | solution 2 for BKAR.constantConfig_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:39:20.035607+00:00
-- url     : https://prove2.me/submissions/ee6d8d96-1899-4813-bb8c-285cdab526a0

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
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
