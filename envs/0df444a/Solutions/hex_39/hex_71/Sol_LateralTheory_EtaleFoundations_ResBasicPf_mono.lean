-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.ResBasicPf.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:53:13.167135+00:00
-- url     : https://prove2.me/submissions/2e33fed3-b0f8-4284-8b59-ac3551aee9a0

import Definitions.hex_98.hex_a5.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionBasicProperties
import Definitions.hex_d1.hex_9e.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionPropertiesOfMathlib
import Theorems.hex_ce.hex_e1.Thm_P2M_LateralTheory_EtaleFoundations_ResBasicPf_res__eq_bc4f806946f8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ResBasicPf
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.ResBasicPf
theorem _root_.solution (F : Shv R) : Mono (resι R F) := by
  have h0 : Mono ((injectiveResolution F).ι.f 0) := inferInstance
  have h2 : Mono ((injectiveResolution F).cochainComplexXIso 0 0 rfl).inv := inferInstance
  rw [resι_eq]; exact @mono_comp _ _ _ _ _ _ h0 _ h2
end LateralTheory.EtaleFoundations.ResBasicPf
