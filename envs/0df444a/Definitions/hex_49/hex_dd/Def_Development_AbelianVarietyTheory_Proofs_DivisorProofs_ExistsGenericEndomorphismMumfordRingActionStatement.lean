-- Prove2me | Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericEndomorphismMumfordRingActionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericEndomorphismMumfordRingActionStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T03:39:35.371188+00:00
-- url     : https://prove2.me/theorems/49ddd631-3075-537d-ae6f-9d573c517c19
-- title:
--   Exists Generic Endomorphism Mumford Ring Action Statement
-- statement:
--   Definitions and structural lemmas for Exists Generic Endomorphism Mumford Ring Action Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenericEndomorphismMumfordRingActionStatement.lean

import Mathlib
import Definitions.hex_35.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericEndomorphismMumfordRingAction
import Definitions.hex_3a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusEndOfPadd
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


