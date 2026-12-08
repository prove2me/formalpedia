-- Prove2me | solution 2 for ProbabilityTheory.continuous_stdSimplexAggregate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:40:13.100985+00:00
-- url     : https://prove2.me/submissions/e2f71d8e-6697-4696-872d-b31847f45a1d

module
public import Definitions.hex_6e.hex_35.Def_Dirichlet_Real_Moments
public import Mathlib.Probability.Moments.Variance
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_23.hex_d8.Def_StdSimplexMeasure_MomentDetermination
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_b4.hex_ba.Def_Dirichlet_Real_Aggregation
public import Theorems.hex_0f.hex_9d.Thm_continuous_stdSimplexAggregate

set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical
theorem solution {κ : Type*} [Fintype κ] (f : ι → κ) :
    Continuous (stdSimplexAggregate (R := ℝ) f) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
