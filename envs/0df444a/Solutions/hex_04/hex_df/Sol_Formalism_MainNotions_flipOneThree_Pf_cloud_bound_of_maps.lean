-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.cloud_bound_of_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:21:31.789548+00:00
-- url     : https://prove2.me/submissions/0ca684d6-1fed-4e6f-8e54-b67493db672b

import Definitions.hex_e9.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudPropOfMapsRetractionBasis
import Definitions.hex_ab.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatRetract
import Definitions.hex_a3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudPropOfMapsBasis
import Theorems.hex_0f.hex_39.Thm_Formalism_MainNotions_flipOneThree_Pf_cloud_prop_of_maps_basis
import Theorems.hex_2d.hex_97.Thm_Formalism_MainNotions_flipOneThree_Pf_cloud_bound_of_prop_and_weyl_dimension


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
theorem _root_.solution (hC : RestCloudMaps) (hBP : BePerfect) (hD3 : DualHeightBasis) (hW : WeylV) : CloudWeightLowerBound :=
  cloud_bound_of_prop_and_weyl_dimension (cloud_prop_of_maps_basis hC hBP hD3) hW
end Formalism.MainNotions.flipOneThree.Pf
