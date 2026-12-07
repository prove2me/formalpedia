-- Prove2me | solution 2 for GroundTheory.Automorphic.fixedVectors_sup_le_inf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:28:03.606075+00:00
-- url     : https://prove2.me/submissions/2f282534-8c88-43d2-869d-650356eb9afc

import Mathlib
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_f8.hex_61.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StabilizerOf
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Set Filter Topology
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V)
theorem solution (K L : Subgroup G) :
    fixedVectors ρ K ⊔ fixedVectors ρ L ≤ fixedVectors ρ (K ⊓ L) := by 
  exact sup_le (fun v hv g hg => hv g hg.1) (fun v hv g hg => hv g hg.2)
