-- Prove2me | Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
-- name    : SeveralComplexVariables_Polydisc
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T22:51:09.639864+00:00
-- url     : https://prove2.me/theorems/a0e4e65b-9f34-4090-96de-6a6f3d24c568
-- title:
--   Polydisc
-- statement:
--   Definitions and structural lemmas for Polydisc, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
namespace SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
def closedPolydisc {ι : Type*} (c : ι → ℂ) (R : ℝ) : Set (ι → ℂ) :=
  Set.pi univ fun i => closedBall (c i) R
def polydiscWithRadii {ι : Type*} (c : ι → ℂ) (r : ι → ℝ) : Set (ι → ℂ) :=
  Set.pi univ fun i => ball (c i) (r i)
def closedPolydiscWithRadii {ι : Type*} (c : ι → ℂ) (r : ι → ℝ) : Set (ι → ℂ) :=
  Set.pi univ fun i => closedBall (c i) (r i)
end SeveralComplexVariables
end


