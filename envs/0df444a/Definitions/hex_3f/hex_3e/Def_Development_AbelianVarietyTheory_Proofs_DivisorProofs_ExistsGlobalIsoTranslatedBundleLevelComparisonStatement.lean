-- Prove2me | Definitions.hex_3f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalIsoTranslatedBundleLevelComparisonStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalIsoTranslatedBundleLevelComparisonStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:51:01.053582+00:00
-- url     : https://prove2.me/theorems/3f3e3093-7d56-5c50-98c8-29f43b8d46a5
-- title:
--   Exists Global Iso Translated Bundle Level Comparison Statement
-- statement:
--   Definitions and structural lemmas for Exists Global Iso Translated Bundle Level Comparison Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalIsoTranslatedBundleLevelComparisonStatement.lean

import Mathlib
import Definitions.hex_34.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalIsoTranslatedBundleLevelComparison
import Mathlib
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_c0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespond
import Definitions.hex_24.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoUniformisationTranslateOrderTwo
import Definitions.hex_e3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTranslateTorsion
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_cc.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftCompPG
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


