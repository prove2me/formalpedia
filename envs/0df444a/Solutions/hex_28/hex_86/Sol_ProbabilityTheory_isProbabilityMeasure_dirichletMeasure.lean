-- Prove2me | solution 1 for ProbabilityTheory.isProbabilityMeasure_dirichletMeasure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:38:28.207438+00:00
-- url     : https://prove2.me/submissions/9043b697-9b24-41ac-8d4a-e43edcc922f0

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Theorems.hex_71.hex_35.Thm_ProbabilityTheory_dirichletMeasure_stdSimplex
public import Theorems.hex_de.hex_5c.Thm_ProbabilityTheory_dirichletMeasure_restrict

set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical
namespace ProbabilityTheory
theorem _root_.solution [Nonempty ι]
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) :
    IsProbabilityMeasure (dirichletMeasure b) := by
  refine ⟨?_⟩
  rw [← dirichletMeasure_restrict b]
  rw [Measure.restrict_apply_univ]
  exact dirichletMeasure_stdSimplex hb
end ProbabilityTheory
