-- Prove2me | Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
-- name    : StdSimplexMeasure_Smooth
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T00:10:43.655649+00:00
-- url     : https://prove2.me/theorems/c86e7c87-9f41-45a4-abb2-f282aa767480
-- title:
--   Smooth
-- statement:
--   Definitions and structural lemmas for Smooth, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Smooth.lean

module
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def ContDiffNearStdSimplex (N : ℕ) (f : (ι → ℝ) → ℂ) : Prop :=
  ∃ U : Set (ι → ℝ), IsOpen U ∧ Convexity.StdSimplex.coordinateSet ℝ ι ⊆ U ∧ ContDiffOn ℝ N f U
def stdSimplexTangentVector (j k : ι) : ι → ℝ :=
  Pi.single j 1 - Pi.single k 1
def stdSimplexTangentDeriv (j k : ι) (f : (ι → ℝ) → ℂ) (u : ι → ℝ) : ℂ :=
  fderiv ℝ f u (stdSimplexTangentVector j k)
def stdSimplexFaceRestriction (i : ι) (f : (ι → ℝ) → ℂ) :
    ({j : ι // j ≠ i} → ℝ) → ℂ :=
  f ∘ stdSimplexCoordMap i
def stdSimplexSlice (i : ι) (t : ℝ) (f : (ι → ℝ) → ℂ) :
    ({j : ι // j ≠ i} → ℝ) → ℂ :=
  fun v => f (stdSimplexCoordMap i (fun j => (1 - t) * v j))
def powerPartitionDenom (M : ℕ) (u : ι → ℝ) : ℂ :=
  ∑ j, (u j : ℂ) ^ M
end DirichletTransform
end


