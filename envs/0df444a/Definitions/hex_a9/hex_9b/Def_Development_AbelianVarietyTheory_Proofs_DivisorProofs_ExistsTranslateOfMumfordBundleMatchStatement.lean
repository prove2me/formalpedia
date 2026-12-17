-- Prove2me | Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslateOfMumfordBundleMatchStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslateOfMumfordBundleMatchStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:22:00.103665+00:00
-- url     : https://prove2.me/theorems/a99b7470-dfa4-507a-b463-3caee038d124
-- title:
--   Exists Translate Of Mumford Bundle Match Statement
-- statement:
--   Definitions and structural lemmas for Exists Translate Of Mumford Bundle Match Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslateOfMumfordBundleMatchStatement.lean

import Mathlib
import Definitions.hex_6a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslateOfMumfordBundleMatch
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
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


