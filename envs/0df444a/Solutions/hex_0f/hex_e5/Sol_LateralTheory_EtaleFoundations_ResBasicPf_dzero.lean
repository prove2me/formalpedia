-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.ResBasicPf.dzero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:53:08.779359+00:00
-- url     : https://prove2.me/submissions/4b22835c-0735-4733-82ff-c999551257b8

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
theorem _root_.solution (F : Shv R) : resι R F ≫ (res R F).d 0 1 = 0 := by
  rw [resι_eq]
  change _ ≫ (injectiveResolution F).cochainComplex.d 0 1 = 0
  rw [InjectiveResolution.cochainComplex_d _ 0 1 0 1 rfl rfl]
  erw [Category.assoc, Iso.inv_hom_id_assoc, InjectiveResolution.ι_f_zero_comp_complex_d_assoc, zero_comp]
  rfl
end LateralTheory.EtaleFoundations.ResBasicPf
