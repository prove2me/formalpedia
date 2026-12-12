-- Prove2me | Definitions.hex_1d.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPulledBackPowerSectionOfLocalLiftsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPulledBackPowerSectionOfLocalLiftsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:57:11.411+00:00
-- url     : https://prove2.me/theorems/1d8ff6b5-e961-569d-a00b-e746a5594861
-- title:
--   Exists Pulled Back Power Section Of Local Lifts Statement
-- statement:
--   Definitions and structural lemmas for Exists Pulled Back Power Section Of Local Lifts Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPulledBackPowerSectionOfLocalLiftsStatement.lean

import Mathlib
import Definitions.hex_40.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPulledBackPowerSectionOfLocalLifts
import Definitions.hex_dd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtLIPreimageMono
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


