-- Prove2me | Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
-- name    : StdSimplexMeasure_Interior
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T07:54:04.49931+00:00
-- url     : https://prove2.me/theorems/c37655b9-bc87-4836-821d-56b1be7afc91
-- title:
--   Interior
-- statement:
--   Definitions and structural lemmas for Interior, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Interior.lean

module
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_74.hex_f3.Def_StdSimplexMeasure_IntrinsicMeasure
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
namespace ProbabilityTheory
variable {ι : Type*} [Fintype ι]
def stdSimplexInterior : Set (ι → ℝ) :=
  {u | u ∈ Convexity.StdSimplex.coordinateSet ℝ ι ∧ ∀ i, 0 < u i}
end ProbabilityTheory
namespace Convexity.StdSimplex
variable {ι : Type*} [Fintype ι]
def positiveInterior : Set (StdSimplex ℝ ι) := {s | ∀ i, 0 < s.weights i}
end Convexity.StdSimplex
end


