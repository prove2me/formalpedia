-- Prove2me | Definitions.hex_31.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCoordinateRatioEqOneUnitSectionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCoordinateRatioEqOneUnitSectionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:09:01.552708+00:00
-- url     : https://prove2.me/theorems/31e1e6f3-fad5-540b-858f-6d2db5bc32a5
-- title:
--   Twisted Coordinate Ratio Eq One Unit Section Statement
-- statement:
--   Definitions and structural lemmas for Twisted Coordinate Ratio Eq One Unit Section Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCoordinateRatioEqOneUnitSectionStatement.lean

import Mathlib
import Definitions.hex_bd.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCoordinateRatioEqOneUnitSection
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_c0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespond
import Definitions.hex_13.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCAndCoordCorrespond
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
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


