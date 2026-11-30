-- Prove2me | solution 1 for GroundTheory.Global.AdeleBaseChange.adeleRingEquiv_eq_adeleMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:10:02.070061+00:00
-- url     : https://prove2.me/submissions/c68953ff-1058-4573-9ea0-2f8d879d910f

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Theorems.hex_3d.hex_e6.Thm_GroundTheory_Global_AdeleBaseChange_adeleMap_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField
open scoped NumberField.AdeleRing NumberField.LiesOver
noncomputable section
open GroundTheory.Global.AdeleBaseChange
variable {L L' : Type*} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
namespace GroundTheory.Global.AdeleBaseChange
theorem _root_.solution (τ : L ≃+* L') (hτ : ∀ l, τ l = algebraMap L L' l) :
    (adeleRingEquiv τ : 𝔸[L] →+* 𝔸[L']) = adeleMap L L' := by
  refine adeleRingHom_ext_rat (fun l ↦ ?_) (fun a ↦ ?_)
  · rw [RingHom.coe_coe, adeleRingEquiv_algebraMap, adeleMap_algebraMap, hτ]
  · rw [RingHom.coe_coe, adeleRingEquiv_adeleMap_rat, adeleMap_adeleMap]
end GroundTheory.Global.AdeleBaseChange
