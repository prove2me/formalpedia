-- Prove2me | solution 1 for MeasureTheory.Measure.memLp_coordinate_of_restrict_stdSimplex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:38:13.634888+00:00
-- url     : https://prove2.me/submissions/8aabef59-63ce-4c26-80b0-23e62317dc9a

module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Dirac
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure
variable {ι : Type*} [Fintype ι]
open scoped Classical
namespace MeasureTheory.Measure
theorem _root_.solution
    {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    (hμ : μ.restrict (Convexity.StdSimplex.coordinateSet ℝ ι) = μ) (i : ι) (p : ENNReal) :
    MemLp (fun u : ι → ℝ => u i) p μ := by
  apply MemLp.of_bound (measurable_pi_apply i).aestronglyMeasurable 1
  have hmem : ∀ᵐ u ∂μ, u ∈ Convexity.StdSimplex.coordinateSet ℝ ι := by
    rw [← hμ]
    exact ae_restrict_mem (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet
  filter_upwards [hmem] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (hu.1 i)]
  exact (Convexity.StdSimplex.mem_Icc_of_mem_coordinateSet hu i).2
end MeasureTheory.Measure
