-- Prove2me | solution 1 for GroundTheory.ProfCoh.card_coind_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:35:34.91949+00:00
-- url     : https://prove2.me/submissions/71903539-e82f-4553-9c8c-34df09e5a86f

import Mathlib
import Definitions.hex_f3.hex_78.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShapiroDefs
import Definitions.hex_dc.hex_b2.Def_GroundTheory_ProfiniteCohomology_EulerCharDefs
import Definitions.hex_96.hex_ef.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeModules
import Definitions.hex_65.hex_47.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ShapiroCoind
import Theorems.hex_e2.hex_9c.Thm_GroundTheory_ProfCoh_coindToCosetFun_bijective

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
open CategoryTheory
universe u
noncomputable section
variable {k G : Type u} [CommRing k] [Group G] (U : Subgroup G) (B : Rep.{u} k U)
namespace GroundTheory.ProfCoh
theorem _root_.solution [Finite (G ⧸ U)] :
    Nat.card (Rep.coind U.subtype B) = Nat.card B ^ U.index := by
  rw [Nat.card_eq_of_bijective _ (coindToCosetFun_bijective U B), Nat.card_fun, Subgroup.index]
end GroundTheory.ProfCoh
