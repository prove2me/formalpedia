-- Prove2me | Definitions.hex_6b.hex_53.Def_Dirichlet_Real_Marginals
-- name    : Dirichlet_Real_Marginals
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T04:47:17.823455+00:00
-- url     : https://prove2.me/theorems/6b5327b1-c13a-57cd-9bac-45b184e558b9
-- title:
--   Marginals
-- statement:
--   Definitions and structural lemmas for Marginals, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Real/Marginals.lean

module
public import Definitions.hex_b4.hex_ba.Def_Dirichlet_Real_Aggregation
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Moments.Variance
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_23.hex_d8.Def_StdSimplexMeasure_MomentDetermination
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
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


