-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_sheaf_short_complex_exact_iff_local_lifts_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:03:40.449187+00:00
-- url     : https://prove2.me/submissions/8cae78f8-6426-4d65-aeff-a8b830645e0d

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_3a.hex_d2.Def_Development_EtaleCohomology_TateTwists_EtaleSheafShortComplexExactIffLocallyLifts
import Definitions.hex_28.hex_6d.Def_Development_EtaleCohomology_TateTwists_EtaleSheafShortComplexExactIffLocalLiftsHolds
import Theorems.hex_0d.hex_d1.Thm_LateralTheory_EtaleFoundations_ExactIffPf_exact_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleSheafShortComplexExactIffLocallyLifts := by
  intro R _ S
  exact LateralTheory.EtaleFoundations.ExactIffPf.exact_iff S
end LateralTheory.EtaleFoundations
