-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.cloud_prop_of_maps_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:19:04.503511+00:00
-- url     : https://prove2.me/submissions/4452a0a5-7caa-4673-8463-9056d5917cbb

import Definitions.hex_e9.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudPropOfMapsRetractionBasis
import Definitions.hex_ab.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatRetract
import Definitions.hex_a3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudPropOfMapsBasis
import Theorems.hex_92.hex_58.Thm_Formalism_MainNotions_flipOneThree_Pf_latRetract
import Theorems.hex_44.hex_37.Thm_Formalism_MainNotions_flipOneThree_Pf_KP_latRetract
import Theorems.hex_b8.hex_e2.Thm_Formalism_MainNotions_flipOneThree_Pf_cloud_prop_of_maps_retraction_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hC : RestCloudMaps) (hBP : BePerfect) (hD3 : DualHeightBasis) : CloudLowerBoundWeyl :=
  cloud_prop_of_maps_retraction_basis hC latRetract hBP hD3
end Formalism.MainNotions.flipOneThree.Pf
