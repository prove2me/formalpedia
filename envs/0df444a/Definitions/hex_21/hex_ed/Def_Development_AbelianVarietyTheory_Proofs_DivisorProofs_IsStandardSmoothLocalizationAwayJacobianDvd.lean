-- Prove2me | Definitions.hex_21.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStandardSmoothLocalizationAwayJacobianDvd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStandardSmoothLocalizationAwayJacobianDvd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T09:07:04.990819+00:00
-- url     : https://prove2.me/theorems/21edaa76-8e62-58cd-8022-faadcb0f5192
-- title:
--   Is Standard Smooth Localization Away Jacobian Dvd
-- statement:
--   Definitions and structural lemmas for Is Standard Smooth Localization Away Jacobian Dvd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsStandardSmoothLocalizationAwayJacobianDvd.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsPatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Pinch
end GlobalTheory.Pinch


