-- Prove2me | solution 1 for GroundTheory.Global.AdeleBaseChange.adeleRingEquiv_snd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:53:42.270549+00:00
-- url     : https://prove2.me/submissions/568a7fdb-7abe-4cbc-aa40-d9f07d92bc78

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Theorems.hex_1f.hex_33.Thm_GroundTheory_Global_AdeleBaseChange_adeleRingEquiv_snd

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
variable {M M' : Type*} [Field M] [NumberField M] [Field M'] [NumberField M']
namespace GroundTheory.Global.AdeleBaseChange
theorem _root_.solution (τ : M ≃+* M') (x : 𝔸[M]) (w' : HeightOneSpectrum (𝓞 M')) :
    (adeleRingEquiv τ x).2 w' = finiteCompletionMap τ w' (x.2 (comapPrime τ w')) :=
  letI : Algebra M M' := (τ : M →+* M').toAlgebra
  adeleRingEquiv_snd τ (fun _ ↦ rfl) x w'
end GroundTheory.Global.AdeleBaseChange
