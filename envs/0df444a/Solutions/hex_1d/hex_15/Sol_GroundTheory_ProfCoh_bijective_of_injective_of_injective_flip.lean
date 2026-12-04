-- Prove2me | solution 1 for GroundTheory.ProfCoh.bijective_of_injective_of_injective_flip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:37:58.044843+00:00
-- url     : https://prove2.me/submissions/e3eb2c5f-7206-4f6a-908f-572b7ec0473e

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal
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
variable {n : ℕ} [NeZero n]
namespace GroundTheory.ProfCoh
theorem _root_.solution {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Finite X] [Finite Y] (β : X →+ Y →+ Z) (t : Z →+ ZMod n)
    (hX : Function.Injective fun x : X => t.comp (β x))
    (hY : Function.Injective fun y : Y => t.comp (β.flip y)) :
    Function.Bijective fun x : X => t.comp (β x) := by
  refine hX.bijective_of_nat_card_le ?_
  calc Nat.card (Y →+ ZMod n) ≤ Nat.card Y := card_addMonoidHom_zmod_le
    _ ≤ Nat.card (X →+ ZMod n) := Nat.card_le_card_of_injective _ hY
    _ ≤ Nat.card X := card_addMonoidHom_zmod_le
end GroundTheory.ProfCoh
