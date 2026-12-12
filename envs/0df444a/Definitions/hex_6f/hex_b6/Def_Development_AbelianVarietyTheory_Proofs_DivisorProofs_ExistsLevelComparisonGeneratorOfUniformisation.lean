-- Prove2me | Definitions.hex_6f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelComparisonGeneratorOfUniformisation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelComparisonGeneratorOfUniformisation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:29:04.293964+00:00
-- url     : https://prove2.me/theorems/6fb6a20c-b967-5a43-b6b7-5fb74f3fd1dc
-- title:
--   Exists Level Comparison Generator Of Uniformisation
-- statement:
--   Definitions and structural lemmas for Exists Level Comparison Generator Of Uniformisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLevelComparisonGeneratorOfUniformisation.lean

import Mathlib
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_c0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespond
import Definitions.hex_24.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoUniformisationTranslateOrderTwo
import Definitions.hex_e3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTranslateTorsion
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_cc.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftCompPG
import Definitions.hex_3f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalIsoTranslatedBundleLevelComparisonStatement
import Definitions.hex_3b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorRatioTranslationTwistIsosStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.MumCmp.LevelCmp
end GlobalTheory.MumCmp.LevelCmp


