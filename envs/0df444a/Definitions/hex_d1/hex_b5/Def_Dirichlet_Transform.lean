-- Prove2me | Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
-- name    : Dirichlet_Transform
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:34:40.980847+00:00
-- url     : https://prove2.me/theorems/d1b56f23-d6ba-4971-af18-b7b42ed6f53e
-- title:
--   Transform
-- statement:
--   Definitions and structural lemmas for Transform, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
public import Mathlib.Analysis.Analytic.Uniqueness
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set
open scoped Classical Topology
@[expose] public section
noncomputable section DirichletTransform
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def dirichletConvergenceRegion (N : ℕ) : Set (ι → ℂ) :=
  {b | ∀ i, -(N : ℝ) < (b i).re}
def shiftedDirichletIntegral (i : ι) :
    List {j : ι // j ≠ i} → (ι → ℂ) → ((ι → ℝ) → ℂ) → ℂ
  | [], b, f => regDirichletIntegral b f
  | j :: l, b, f =>
      shiftedDirichletIntegral i l (b + Pi.single (j : ι) 1 - Pi.single i 1) f -
        shiftedDirichletIntegral i l (b + Pi.single (j : ι) 1)
          (stdSimplexTangentDeriv j i f)
def shiftRegion (i : ι) (l : List {j : ι // j ≠ i}) : Set (ι → ℂ) :=
  {b | (l.length : ℝ) < (b i).re ∧ ∀ j : {j : ι // j ≠ i},
    0 < (b j).re + (l.count j : ℝ)}
def shiftList (i : ι) (N : ℕ) : List {j : ι // j ≠ i} :=
  (List.replicate N (Finset.univ.toList : List {j : ι // j ≠ i})).flatten
end DirichletTransform
end DirichletTransform


