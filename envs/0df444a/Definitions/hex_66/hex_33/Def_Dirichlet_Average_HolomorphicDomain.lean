-- Prove2me | Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
-- name    : Dirichlet_Average_HolomorphicDomain
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:54:17.04336+00:00
-- url     : https://prove2.me/theorems/6633ce20-0dd7-5d1f-b829-2c99eb403c43
-- title:
--   Holomorphic Domain
-- statement:
--   Definitions and structural lemmas for Holomorphic Domain, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/HolomorphicDomain.lean

module
public import Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter Metric
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def IsJointRegCarlsonContinuationOn (D : Set ℂ) (f : ℂ → ℂ)
    (G : ((ι → ℂ) × (ι → ℂ)) → ℂ) : Prop :=
  AnalyticOnNhd ℂ G {p | Set.range p.2 ⊆ D} ∧
    ∀ z, convexHull ℝ (Set.range z) ⊆ D →
      Set.EqOn (fun b => G (b, z))
        (fun b => regCarlsonDirichletAverage b z f) mvBetaConvergent
end DirichletTransform
end


