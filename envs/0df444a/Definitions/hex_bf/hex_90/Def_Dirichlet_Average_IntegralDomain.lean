-- Prove2me | Definitions.hex_bf.hex_90.Def_Dirichlet_Average_IntegralDomain
-- name    : Dirichlet_Average_IntegralDomain
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:55:42.363655+00:00
-- url     : https://prove2.me/theorems/bf9092a0-2df8-523c-a5a7-30b946059452
-- title:
--   Integral Domain
-- statement:
--   Definitions and structural lemmas for Integral Domain, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/IntegralDomain.lean

module
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonIntegralNodeDomain (D : Set ℂ) : Set (ι → ℂ) :=
  {z | convexHull ℝ (Set.range z) ⊆ D}
end DirichletTransform
end


