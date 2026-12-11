-- Prove2me | Definitions.hex_93.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianPartHomUniformisedGroups
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianPartHomUniformisedGroups
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:57:38.84954+00:00
-- url     : https://prove2.me/theorems/93cf3bcb-2a51-558b-80ae-ebb7cea4a04c
-- title:
--   Exists Abelian Part Hom Uniformised Groups
-- statement:
--   Definitions and structural lemmas for Exists Abelian Part Hom Uniformised Groups, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAbelianPartHomUniformisedGroups.lean

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_5d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEndomorphismActionUniformizationData
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEndomorphismAlgebraisingThickenings
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
namespace GlobalTheory.Mum.Two
end GlobalTheory.Mum.Two


