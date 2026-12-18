-- Prove2me | Definitions.hex_9e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComesFromBaseStableUnderPullbackOfDataStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComesFromBaseStableUnderPullbackOfDataStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T01:25:13.817926+00:00
-- url     : https://prove2.me/theorems/9e98da3d-3f2b-5437-b070-65639ea5e85f
-- title:
--   Comes From Base Stable Under Pullback Of Data Statement
-- statement:
--   Definitions and structural lemmas for Comes From Base Stable Under Pullback Of Data Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComesFromBaseStableUnderPullbackOfDataStatement.lean

import Mathlib
import Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComesFromBaseStableUnderPullbackOfData
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


