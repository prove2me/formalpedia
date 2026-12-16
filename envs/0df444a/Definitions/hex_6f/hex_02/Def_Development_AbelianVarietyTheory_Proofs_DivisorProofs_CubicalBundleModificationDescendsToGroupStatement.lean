-- Prove2me | Definitions.hex_6f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalBundleModificationDescendsToGroupStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalBundleModificationDescendsToGroupStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:09:23.413106+00:00
-- url     : https://prove2.me/theorems/6f023395-7b3f-5c6a-aa92-7c7578940c0d
-- title:
--   Cubical Bundle Modification Descends To Group Statement
-- statement:
--   Definitions and structural lemmas for Cubical Bundle Modification Descends To Group Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubicalBundleModificationDescendsToGroupStatement.lean

import Mathlib
import Definitions.hex_69.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalBundleModificationDescendsToGroup
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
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


