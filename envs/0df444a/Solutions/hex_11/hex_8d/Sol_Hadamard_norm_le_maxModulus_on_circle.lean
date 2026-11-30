-- Prove2me | solution 1 for Hadamard.norm_le_maxModulus_on_circle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:26:39.868815+00:00
-- url     : https://prove2.me/submissions/e7ddf683-8fb1-4b6f-ba38-8abce4f1a275

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Polynomial.Degree.Defs
import Definitions.hex_31.hex_26.Def_FunctionsOfOneComplexVariable_EntireLog
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution (f : ℂ → ℂ) (hf : Continuous f)
    {r : ℝ} {z : ℂ} (hz : ‖z‖ = r) : ‖f z‖ ≤ maxModulus f r := by
  -- The defining set for `maxModulus f r` contains `‖f z‖`.
  have hmem : ‖f z‖ ∈ {y : ℝ | ∃ ζ : ℂ, ‖ζ‖ = r ∧ y = ‖f ζ‖} := ⟨z, hz, rfl⟩
  -- Identify the defining set with the continuous image of the sphere.
  have hset_eq : {y : ℝ | ∃ ζ : ℂ, ‖ζ‖ = r ∧ y = ‖f ζ‖}
      = ((fun ζ : ℂ => ‖f ζ‖) '' Metric.sphere (0 : ℂ) r) := by
    ext y; constructor
    · intro hy; rcases hy with ⟨ζ, hζ, rfl⟩
      exact ⟨ζ, by simpa [Metric.mem_sphere, dist_eq_norm] using hζ, rfl⟩
    · intro hy; rcases hy with ⟨ζ, hζ, rfl⟩
      exact ⟨ζ, by simpa [Metric.mem_sphere, dist_eq_norm] using hζ, rfl⟩
  -- The image of a compact set by a continuous map into ℝ is bounded above.
  have hK : IsCompact (Metric.sphere (0 : ℂ) r) := isCompact_sphere _ _
  have hcont : Continuous fun ζ : ℂ => ‖f ζ‖ := (hf.norm)
  have hImCompact : IsCompact ((fun ζ : ℂ => ‖f ζ‖) '' Metric.sphere (0 : ℂ) r) :=
    hK.image hcont
  have h_bdd' : BddAbove ((fun ζ : ℂ => ‖f ζ‖) '' Metric.sphere (0 : ℂ) r) := hImCompact.bddAbove
  have h_bdd : BddAbove {y : ℝ | ∃ ζ : ℂ, ‖ζ‖ = r ∧ y = ‖f ζ‖} := by simpa [hset_eq] using h_bdd'
  exact le_csSup h_bdd (by simpa [hset_eq] using hmem)
end Hadamard
