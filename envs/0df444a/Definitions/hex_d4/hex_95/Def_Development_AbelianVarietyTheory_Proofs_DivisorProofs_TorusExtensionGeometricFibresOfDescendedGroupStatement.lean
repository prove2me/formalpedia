-- Prove2me | Definitions.hex_d4.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionGeometricFibresOfDescendedGroupStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionGeometricFibresOfDescendedGroupStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:21:45.386102+00:00
-- url     : https://prove2.me/theorems/d495866f-6287-58d2-b827-172bc8c9953d
-- title:
--   Torus Extension Geometric Fibres Of Descended Group Statement
-- statement:
--   Definitions and structural lemmas for Torus Extension Geometric Fibres Of Descended Group Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionGeometricFibresOfDescendedGroupStatement.lean

import Mathlib
import Definitions.hex_d6.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionGeometricFibresOfDescendedGroup
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_0c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ProdSurjectiveGeometricPoints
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


