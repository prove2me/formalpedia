-- Prove2me | solution 1 for GroundTheory.ProfCoh.bijective_dualRepPost
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:43.18683+00:00
-- url     : https://prove2.me/submissions/5dafd87b-9f37-47ed-a7a3-c404a04696bf

import Mathlib
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b6.hex_48.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Primary
import Theorems.hex_ac.hex_f0.Thm_GroundTheory_ProfCoh_bijective_toDualDual
import Theorems.hex_19.hex_da.Thm_GroundTheory_ProfCoh_card_dualRep_le
import Theorems.hex_53.hex_78.Thm_GroundTheory_ProfCoh_finite_of_nonempty_addEquiv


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
variable {G : Type u} [Group G]
variable (D Dq : Rep.{u} (ULift.{u} ℤ) G) (j : Dq ⟶ D) (M : Rep.{u} (ULift.{u} ℤ) G)
namespace GroundTheory.ProfCoh
theorem _root_.solution {N q : ℕ} [NeZero N] [NeZero q] (hD : Nonempty (D ≃+ ZMod N))
    (hDq : Nonempty (Dq ≃+ ZMod q)) (hj : Function.Injective j.hom) [Finite M]
    (hM : ∀ m : M, q • m = 0) : Function.Bijective (dualRepPost D Dq j M).hom := by
  have : Finite D := finite_of_nonempty_addEquiv hD
  have : Finite Dq := finite_of_nonempty_addEquiv hDq
  have : Finite (dualRep D M) := finite_dualRep
  have : Finite (dualRep Dq M) := finite_dualRep
  have : Finite (dualRep Dq (dualRep Dq M)) := finite_dualRep
  refine Function.Injective.bijective_of_nat_card_le (fun f f' hff' => ?_) ?_
  · exact LinearMap.ext fun m => hj (LinearMap.congr_fun hff' m)
  · calc Nat.card (dualRep D M) ≤ Nat.card M := card_dualRep_le hD
      _ ≤ Nat.card (dualRep Dq (dualRep Dq M)) :=
          Nat.card_le_card_of_injective _ (bijective_toDualDual hDq hM).1
      _ ≤ Nat.card (dualRep Dq M) := card_dualRep_le hDq
end GroundTheory.ProfCoh
