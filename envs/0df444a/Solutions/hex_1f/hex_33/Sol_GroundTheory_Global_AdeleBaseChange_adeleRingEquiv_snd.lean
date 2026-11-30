-- Prove2me | solution 1 for GroundTheory.Global.AdeleBaseChange.adeleRingEquiv_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:41:17.466212+00:00
-- url     : https://prove2.me/submissions/98231160-5ba2-4611-877a-699665e31432

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Theorems.hex_04.hex_59.Thm_GroundTheory_Global_AdeleBaseChange_adeleRingEquiv_eq_adeleMap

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
theorem _root_.solution (τ : L ≃+* L') (hτ : ∀ l, τ l = algebraMap L L' l) (x : 𝔸[L])
    (w' : HeightOneSpectrum (𝓞 L')) :
    (adeleRingEquiv τ x).2 w' = SemiLocal.completionMap (below L w') w' (x.2 (below L w')) := by
  rw [← RingHom.coe_coe, adeleRingEquiv_eq_adeleMap τ hτ]
  rfl
end GroundTheory.Global.AdeleBaseChange
