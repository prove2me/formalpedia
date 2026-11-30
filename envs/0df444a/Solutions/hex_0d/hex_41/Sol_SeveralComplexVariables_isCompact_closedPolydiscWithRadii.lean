-- Prove2me | solution 1 for SeveralComplexVariables.isCompact_closedPolydiscWithRadii
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:28:30.626898+00:00
-- url     : https://prove2.me/submissions/35bf5fc6-8d73-4eb6-837c-d4817fe4ff38

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc

set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {ι : Type*} (c : ι → ℂ) (r : ι → ℝ) :
    IsCompact (closedPolydiscWithRadii c r) :=
  isCompact_univ_pi fun i => isCompact_closedBall (c i) (r i)
end SeveralComplexVariables
