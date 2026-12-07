-- Prove2me | solution 2 for UpperTheory.V.Base.coe_selRep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:20.643209+00:00
-- url     : https://prove2.me/submissions/2ec3eec0-087e-4665-b1a0-26a5c9bb39b8

import Mathlib
import Definitions.hex_b5.hex_47.Def_ReciprocityTheory_GaloisValuations_ContinuousConstSMulQuotient
import Definitions.hex_31.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_RestrictionMemInvariantH1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal
open UpperTheory UpperTheory.V UpperTheory.V.Base
variable {R G M : Type} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M] [Module R M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
variable [IsTopologicalGroup G] [DiscreteTopology M]
theorem solution (ρ : Representation R G M) (U : Subgroup G) [U.Normal] {𝒟 : Set (Subgroup G)} (h𝒟 : ConjStable 𝒟)
    (g : G) (x : LocSel ρ U 𝒟) : (selRep ρ U h𝒟 g x : H1U ρ U) = conjRep ρ U g x := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
