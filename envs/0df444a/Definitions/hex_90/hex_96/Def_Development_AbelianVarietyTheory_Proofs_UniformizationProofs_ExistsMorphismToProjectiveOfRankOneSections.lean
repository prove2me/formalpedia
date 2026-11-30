-- Prove2me | Definitions.hex_90.hex_96.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMorphismToProjectiveOfRankOneSections
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMorphismToProjectiveOfRankOneSections
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:19:11.949142+00:00
-- url     : https://prove2.me/theorems/90968cad-fbd4-40c6-b171-c41502e2a9aa
-- title:
--   Exists Morphism To Projective Of Rank One Sections
-- statement:
--   Definitions and structural lemmas for Exists Morphism To Projective Of Rank One Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsMorphismToProjectiveOfRankOneSections.lean

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfThickenings
import Definitions.hex_9a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomEqOfProportional
import Definitions.hex_e9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRankOneBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.RankMap
end GlobalTheory.RankMap


