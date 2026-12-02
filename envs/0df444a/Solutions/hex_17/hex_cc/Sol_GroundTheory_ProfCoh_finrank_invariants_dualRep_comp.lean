-- Prove2me | solution 1 for GroundTheory.ProfCoh.finrank_invariants_dualRep_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:56:13.920049+00:00
-- url     : https://prove2.me/submissions/2a6f4665-1af6-4be3-8847-b5f6e4c58e27

import Mathlib
import Definitions.hex_41.hex_fa.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnitsPerm
import Definitions.hex_ee.hex_f8.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CoprimeTwist
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ae.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants
import Theorems.hex_72.hex_f2.Thm_GroundTheory_ProfCoh_invariants_comp_eq_range
import Theorems.hex_8a.hex_b2.Thm_GroundTheory_ProfCoh_finrank_invariants_eq_of_linearEquiv
import Theorems.hex_8b.hex_12.Thm_GroundTheory_ProfCoh_finrank_dual_invariants
import Theorems.hex_06.hex_2e.Thm_GroundTheory_ProfCoh_dualLineEquiv_comm
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open Representation MulAction
open scoped TensorProduct
universe u
noncomputable section
variable {k G : Type u} [Field k] [Group G] (T M : Rep.{u} k G)
variable (hT : Module.finrank k T = 1)
include hT
namespace GroundTheory.ProfCoh
theorem _root_.solution [Module.Finite k M] (P : Subgroup G) [P.Normal]
    (hN : ∀ (g : P) (n : homRep T M), (homRep T M).ρ g n = n)
    {H : Type*} [Group H] (ψ : H →* G) [Fintype ((QuotientGroup.mk' P).comp ψ).range]
    (hD : (Fintype.card ((QuotientGroup.mk' P).comp ψ).range : k) ≠ 0) :
    Module.finrank k (Representation.invariants ((dualRep T M).ρ.comp ψ)) =
      Module.finrank k (Representation.invariants
        ((quotientRep P (homRep T M) hN).comp ((QuotientGroup.mk' P).comp ψ).range.subtype)) := by
  have : Module.Finite k T := Module.finite_of_finrank_eq_succ hT
  have : Module.Finite k (T →ₗ[k] M) := inferInstance
  rw [finrank_invariants_eq_of_linearEquiv ((dualRep T M).ρ.comp ψ) (dualLineEquiv T M hT)
    (σ := ((homRep T M).ρ.dual).comp ψ) fun h f => dualLineEquiv_comm T M hT (ψ h) f]
  have e : ((homRep T M).ρ.dual).comp ψ =
      ((quotientRep P (homRep T M) hN).dual).comp ((QuotientGroup.mk' P).comp ψ) := rfl
  rw [e, invariants_comp_eq_range]
  exact finrank_dual_invariants ((quotientRep P (homRep T M) hN).comp
    ((QuotientGroup.mk' P).comp ψ).range.subtype) hD
end GroundTheory.ProfCoh
