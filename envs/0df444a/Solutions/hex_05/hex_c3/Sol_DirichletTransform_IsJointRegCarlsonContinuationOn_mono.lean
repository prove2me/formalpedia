-- Prove2me | solution 1 for DirichletTransform.IsJointRegCarlsonContinuationOn.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:56:07.62887+00:00
-- url     : https://prove2.me/submissions/49f8a3d3-43eb-4bbe-b946-af70246737bc

module
public import Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
namespace IsJointRegCarlsonContinuationOn
theorem _root_.solution
    {D V : Set ℂ} {f : ℂ → ℂ} {G : ((ι → ℂ) × (ι → ℂ)) → ℂ}
    (hG : IsJointRegCarlsonContinuationOn D f G) (hVD : V ⊆ D) :
    IsJointRegCarlsonContinuationOn V f G :=
  ⟨hG.1.mono (fun _ hp => hp.trans hVD), fun z hz => hG.2 z (hz.trans hVD)⟩
end IsJointRegCarlsonContinuationOn
end DirichletTransform
