-- Prove2me | solution 1 for MeasureTheory.Measure.ae_weighted_hyperplane
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:26:29.315487+00:00
-- url     : https://prove2.me/submissions/28ec8e1c-c1a9-4ad1-859e-1c4ad13ffb44

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_1c.hex_36.Def_StdSimplexMeasure_FiniteDimensionalHyperplane
public import Theorems.hex_3e.hex_eb.Thm_MeasureTheory_Measure_pi_weighted_hyperplane

set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasurableEquiv
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure
namespace MeasureTheory.Measure
theorem _root_.solution {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ j, SigmaFinite (μ j)] (a : ι → ℝ) (i : ι)
    [NullSingletonClass (μ i)] (hi : a i ≠ 0) (c : ℝ) :
    ∀ᵐ x ∂Measure.pi μ, ∑ j, a j * x j ≠ c :=
  compl_mem_ae_iff.2 (pi_weighted_hyperplane μ a i hi c)
end MeasureTheory.Measure
