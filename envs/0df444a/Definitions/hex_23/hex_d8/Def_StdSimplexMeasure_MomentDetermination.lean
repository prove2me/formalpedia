-- Prove2me | Definitions.hex_23.hex_d8.Def_StdSimplexMeasure_MomentDetermination
-- name    : StdSimplexMeasure_MomentDetermination
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T08:42:34.532103+00:00
-- url     : https://prove2.me/theorems/23d89627-7f4d-5cce-9a00-30328ebc9fcb
-- title:
--   Moment Determination
-- statement:
--   Definitions and structural lemmas for Moment Determination, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/MomentDetermination.lean

module
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace ProbabilityTheory
open scoped ENNReal
end ProbabilityTheory
end


