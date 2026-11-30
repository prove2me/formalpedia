-- Prove2me | solution 1 for GroundTheory.ProfCoh.zmod_exists_apply_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:00:45.351502+00:00
-- url     : https://prove2.me/submissions/a564c595-f83d-4fde-ba05-0084c33b10bc

import Mathlib
import Definitions.hex_07.hex_64.Def_GroundTheory_ProfiniteCohomology_TorsionDualFinite
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Theorems.hex_a4.hex_ed.Thm_GroundTheory_ProfCoh_zmodToQZ_zmodOfQZ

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
open Function
variable {n : ℕ}
variable [NeZero n]
namespace GroundTheory.ProfCoh
theorem _root_.solution {A : Type*} [AddCommGroup A] (hA : ∀ a : A, n • a = 0)
    {a : A} (ha : a ≠ 0) : ∃ χ : A →+ ZMod n, χ a ≠ 0 := by
  obtain ⟨f, hf⟩ := QZ.exists_apply_ne_zero ha
  have hf' : ∀ x, n • f x = 0 := fun x => by rw [← map_nsmul, hA, map_zero]
  refine ⟨zmodOfQZ f hf', fun h => hf ?_⟩
  rw [← zmodToQZ_zmodOfQZ f hf' a, h, map_zero]
end GroundTheory.ProfCoh
