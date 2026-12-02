-- Prove2me | solution 1 for GroundTheory.ProfCoh.card_dualRep_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:06:10.697997+00:00
-- url     : https://prove2.me/submissions/44ec5377-ff2e-40ab-a4f8-6a5a6d1add07

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
import Theorems.hex_9b.hex_d2.Thm_GroundTheory_ProfCoh_card_addMonoidHom_zmod_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
attribute [local instance 3000] zmodULiftModule
variable {G : Type u} [Group G] {n : ℕ}
variable {D M : Rep.{u} (ULift.{u} ℤ) G}
namespace GroundTheory.ProfCoh
theorem _root_.solution [NeZero n] (hD : Nonempty (D ≃+ ZMod n)) [Finite M] :
    Nat.card (dualRep D M) ≤ Nat.card M := by
  obtain ⟨e⟩ := hD
  let F : (M →ₗ[ULift.{u} ℤ] D) → (M →+ ZMod n) := fun f => e.toAddMonoidHom.comp f.toAddMonoidHom
  have hF : Function.Injective F := fun f f' h => LinearMap.ext fun m =>
    e.injective (DFunLike.congr_fun h m)
  exact (Nat.card_le_card_of_injective F hF).trans card_addMonoidHom_zmod_le
end GroundTheory.ProfCoh
