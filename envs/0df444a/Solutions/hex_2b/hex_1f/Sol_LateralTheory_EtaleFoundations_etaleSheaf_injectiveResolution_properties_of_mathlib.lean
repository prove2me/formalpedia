-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etaleSheaf_injectiveResolution_properties_of_mathlib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:07:40.722972+00:00
-- url     : https://prove2.me/submissions/faa9602c-c4bf-401c-83a1-aa839554c596

import Definitions.hex_98.hex_a5.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionBasicProperties
import Definitions.hex_d1.hex_9e.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionPropertiesOfMathlib
import Theorems.hex_1c.hex_f1.Thm_LateralTheory_EtaleFoundations_ResBasicPf_kinj
import Theorems.hex_bf.hex_46.Thm_LateralTheory_EtaleFoundations_ResBasicPf_inj
import Theorems.hex_36.hex_56.Thm_LateralTheory_EtaleFoundations_ResBasicPf_ge
import Theorems.hex_77.hex_5a.Thm_LateralTheory_EtaleFoundations_ResBasicPf_qis
import Theorems.hex_39.hex_71.Thm_LateralTheory_EtaleFoundations_ResBasicPf_mono
import Theorems.hex_0f.hex_e5.Thm_LateralTheory_EtaleFoundations_ResBasicPf_dzero
import Theorems.hex_8f.hex_84.Thm_LateralTheory_EtaleFoundations_ResBasicPf_aug_nat
import Theorems.hex_a2.hex_18.Thm_P2M_LateralTheory_EtaleFoundations_ResBasicPf___nat_c8c8e3d376dc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.EtaleFoundations.ResBasicPf
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleInjectiveResolutionBasicProperties := by
  intro R _ F
  exact ⟨kinj F, inj F, ge F, qis F, rfl, mono F, dzero F, fun G φ => ⟨aug_nat φ, ι_nat φ⟩⟩
end LateralTheory.EtaleFoundations
