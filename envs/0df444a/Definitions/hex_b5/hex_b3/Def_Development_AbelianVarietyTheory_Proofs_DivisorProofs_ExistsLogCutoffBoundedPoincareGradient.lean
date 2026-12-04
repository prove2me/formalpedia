-- Prove2me | Definitions.hex_b5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogCutoffBoundedPoincareGradient
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogCutoffBoundedPoincareGradient
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T11:34:46.150201+00:00
-- url     : https://prove2.me/theorems/b5b30516-b744-5bf2-812b-d9d863290bbf
-- title:
--   Exists Log Cutoff Bounded Poincare Gradient
-- statement:
--   Definitions and structural lemmas for Exists Log Cutoff Bounded Poincare Gradient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogCutoffBoundedPoincareGradient.lean

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
namespace GlobalTheory.GoodTop
noncomputable def logCutoff (k : ℕ) (z : ℂ) : ℝ :=
  if z = 0 then 0 else Real.smoothTransition (2 + Real.log ‖z‖ / ((k : ℝ) + 1))
end GlobalTheory.GoodTop


