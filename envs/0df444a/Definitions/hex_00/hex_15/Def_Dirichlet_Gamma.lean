-- Prove2me | Definitions.hex_00.hex_15.Def_Dirichlet_Gamma
-- name    : Dirichlet_Gamma
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T09:34:04.157944+00:00
-- url     : https://prove2.me/theorems/00150947-880c-50ba-8b11-f48694d0901e
-- title:
--   Gamma
-- statement:
--   Definitions and structural lemmas for Gamma, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Gamma.lean

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal Classical
namespace ProbabilityTheory
variable {ι : Type*} [Fintype ι]
def simplexNormalize (x : ι → ℝ) : ι → ℝ := fun i => x i / ∑ j, x j
section RandomVariables
variable [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ι → Ω → ℝ} {b : ι → ℝ} {r : ℝ}
end RandomVariables
end ProbabilityTheory
end


