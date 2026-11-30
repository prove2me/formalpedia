-- Prove2me | Definitions.hex_92.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointEigenbasisBaseChangeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointEigenbasisBaseChangeStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:56:46.8283+00:00
-- url     : https://prove2.me/theorems/921a7262-60e6-55b5-8a9c-0e3f31573192
-- title:
--   Framed Point Eigenbasis Base Change Statement
-- statement:
--   Definitions and structural lemmas for Framed Point Eigenbasis Base Change Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FramedPointEigenbasisBaseChangeStatement.lean

import Mathlib
import Definitions.hex_80.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointEigenbasisBaseChange
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames


