-- Prove2me | Definitions.hex_4f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTripleOnDescendedGroupStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTripleOnDescendedGroupStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T02:14:20.254293+00:00
-- url     : https://prove2.me/theorems/4fbe120e-258a-5dbf-9a1f-26bd323d0b99
-- title:
--   Exists Triple On Descended Group Statement
-- statement:
--   Definitions and structural lemmas for Exists Triple On Descended Group Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTripleOnDescendedGroupStatement.lean

import Mathlib
import Definitions.hex_7e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTripleOnDescendedGroup
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


