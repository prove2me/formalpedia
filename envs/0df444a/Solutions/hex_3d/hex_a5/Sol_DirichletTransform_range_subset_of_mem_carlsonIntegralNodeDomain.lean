-- Prove2me | solution 1 for DirichletTransform.range_subset_of_mem_carlsonIntegralNodeDomain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:39:12.663132+00:00
-- url     : https://prove2.me/submissions/c34dd824-99e7-4aab-8676-098e44ba91ae

module
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Definitions.hex_bf.hex_90.Def_Dirichlet_Average_IntegralDomain

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {D : Set ℂ} {z : ι → ℂ}
    (hz : z ∈ carlsonIntegralNodeDomain D) : Set.range z ⊆ D :=
  (subset_convexHull ℝ (Set.range z)).trans hz
end DirichletTransform
