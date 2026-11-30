-- Prove2me | solution 1 for LZCBorelCaratheodory.div_one_sub_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:45:41.981603+00:00
-- url     : https://prove2.me/submissions/f0b47787-a78e-45c5-84d8-ced7f60f7e43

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
theorem _root_.solution {x y : ℝ} (_hx : 0 ≤ x) (hy : y < 1) (hxy : x ≤ y) :
    x / (1 - x) ≤ y / (1 - y) := by
  have hx1 : x < 1 := lt_of_le_of_lt hxy hy
  have h1x : 0 < 1 - x := by linarith
  have h1y : 0 < 1 - y := by linarith
  exact (div_le_div_iff₀ h1x h1y).2 (by nlinarith)
end LZCBorelCaratheodory
