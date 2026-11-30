-- Prove2me | solution 1 for LZCBorelCaratheodory.mobius_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:40:31.053548+00:00
-- url     : https://prove2.me/submissions/59d1537c-aa87-4d90-ad6a-b0dedf3ac8bf

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory

set_option autoImplicit false
open Complex Real Filter Topology
open scoped BigOperators ComplexConjugate
open LZCBorelCaratheodory
noncomputable section
namespace LZCBorelCaratheodory
theorem _root_.solution (a : ℝ) (w : ℂ) (hw : (2 * a : ℂ) - w ≠ 0) :
    DifferentiableAt ℂ (mobius a) w := by
  unfold mobius
  apply DifferentiableAt.div
  · exact differentiableAt_id
  · apply DifferentiableAt.sub
    · exact differentiableAt_const _
    · exact differentiableAt_id
  · exact hw
end LZCBorelCaratheodory
