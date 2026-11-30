-- Prove2me | Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
-- name    : Dirichlet_Average_Continuation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:52:15.440497+00:00
-- url     : https://prove2.me/theorems/83709983-992b-4b03-b22c-11114aba4cd2
-- title:
--   Continuation
-- statement:
--   Definitions and structural lemmas for Continuation, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Continuation.lean

module
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_cd.hex_ca.Def_Dirichlet_Average_Bridge
public import Definitions.hex_1a.hex_b3.Def_SeveralComplexVariables_AnalyticUniqueness
public import Mathlib.Analysis.Analytic.Uniqueness
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section CarlsonDirichletAverage
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def IsRegCarlsonContinuation (f : ℂ → ℂ) (z : ι → ℂ)
    (G : (ι → ℂ) → ℂ) : Prop :=
  AnalyticOnNhd ℂ G Set.univ ∧
    Set.EqOn G (fun b ↦ regCarlsonDirichletAverage b z f) mvBetaConvergent
end DirichletTransform
end CarlsonDirichletAverage


