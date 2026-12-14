-- Prove2me | solution 2 for Formalism.FN.GjScaling.measurableSet_boxJ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:24:34.000404+00:00
-- url     : https://prove2.me/submissions/5772b5f1-68d4-4b41-bf28-4c082d06f54c

import Mathlib
import Definitions.hex_46.hex_e9.Def_Formalism_SuccessiveMinima_DefsMink
import Definitions.hex_fb.hex_01.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_GjScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Module Metric Set
open scoped Pointwise ENNReal
noncomputable section
open Formalism Formalism.FN
open Formalism.FN.GjScaling
variable {ι : Type*} [Fintype ι]
variable (n j : ℕ)
theorem solution : MeasurableSet (boxJ n j) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold boxJ; first | fun_prop | continuity | measurability | simp_all | aesop)
