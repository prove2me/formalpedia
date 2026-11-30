-- Prove2me | Definitions.hex_6e.hex_35.Def_Dirichlet_Real_Moments
-- name    : Dirichlet_Real_Moments
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T09:35:48.013708+00:00
-- url     : https://prove2.me/theorems/6e3547e2-1467-4a66-bf20-2a32e85f3b6b
-- title:
--   Moments
-- statement:
--   Definitions and structural lemmas for Moments, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Moments.lean

module
public import Mathlib.Probability.Moments.Variance
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
@[expose] public section
noncomputable section DirichletDistribution
namespace ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical
end ProbabilityTheory
end DirichletDistribution


