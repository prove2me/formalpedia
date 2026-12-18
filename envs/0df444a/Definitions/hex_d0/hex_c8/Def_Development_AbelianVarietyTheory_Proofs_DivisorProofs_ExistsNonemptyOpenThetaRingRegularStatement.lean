-- Prove2me | Definitions.hex_d0.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonemptyOpenThetaRingRegularStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonemptyOpenThetaRingRegularStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T01:08:16.258732+00:00
-- url     : https://prove2.me/theorems/d0c8a1de-418f-5488-8579-c94e00eddf79
-- title:
--   Exists Nonempty Open Theta Ring Regular Statement
-- statement:
--   Definitions and structural lemmas for Exists Nonempty Open Theta Ring Regular Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonemptyOpenThetaRingRegularStatement.lean

import Mathlib
import Definitions.hex_4f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonemptyOpenThetaRingRegular
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR


