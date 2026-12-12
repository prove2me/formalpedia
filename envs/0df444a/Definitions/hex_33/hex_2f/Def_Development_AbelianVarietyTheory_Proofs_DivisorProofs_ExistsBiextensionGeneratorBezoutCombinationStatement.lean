-- Prove2me | Definitions.hex_33.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBiextensionGeneratorBezoutCombinationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBiextensionGeneratorBezoutCombinationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:25:29.433177+00:00
-- url     : https://prove2.me/theorems/332f77c1-f8a2-5e15-86d4-014199166b2f
-- title:
--   Exists Biextension Generator Bezout Combination Statement
-- statement:
--   Definitions and structural lemmas for Exists Biextension Generator Bezout Combination Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBiextensionGeneratorBezoutCombinationStatement.lean

import Mathlib
import Definitions.hex_89.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBiextensionGeneratorBezoutCombination
import Mathlib
import Definitions.hex_d7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTranspose
import Definitions.hex_f9.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFactorNontrivial
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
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


