-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance.exists_mem_ball_avoiding_finset_of_null
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:28.992478+00:00
-- url     : https://prove2.me/submissions/054ce917-7a7c-45c5-b89a-010c2a00862e

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Definitions.hex_fb.hex_be.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFiniteAvoidance
import Theorems.hex_5d.hex_32.Thm_NRR_FoxNeuwirthOrderComplex_RouteBFiniteAvoidance_exists_mem_avoiding_finset_of_null

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance
open MeasureTheory
variable {E ι : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
namespace NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance
theorem _root_.solution
    (μ : Measure E)
    (bad : ι → Set E)
    (indices : Finset ι)
    (center : E)
    (radius : ℝ)
    (hball : μ (Metric.ball center radius) ≠ 0)
    (hnull : ∀ i ∈ indices, μ (bad i) = 0) :
    ∃ x ∈ Metric.ball center radius, ∀ i ∈ indices, x ∉ bad i :=
  exists_mem_avoiding_finset_of_null
    μ bad indices (Metric.ball center radius) hball hnull
end NRR.FoxNeuwirthOrderComplex.RouteBFiniteAvoidance
