-- Prove2me | solution 1 for UpperTheory.Gal.Int.Geo.geoOne_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:40:34.684969+00:00
-- url     : https://prove2.me/submissions/fe679122-4871-4da8-977a-8e08445fb55e

import Mathlib
import Definitions.hex_98.hex_56.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_MapInvMul
import Definitions.hex_33.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PackExOf
import Definitions.hex_c4.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_GeoOneOfParts
import Theorems.hex_a7.hex_92.Thm_UpperTheory_Gal_Int_Geo_geoOne_of
import Theorems.hex_f0.hex_47.Thm_UpperTheory_Gal_Int_Geo_packEx_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Geo
namespace UpperTheory.Gal.Int.Geo
theorem _root_.solution (h₁ : Steps) (h₂ : KSAll) (h₃ : PlanEx) : GeoOne := geoOne_of h₁ (packEx_of h₂ h₃)
end UpperTheory.Gal.Int.Geo
