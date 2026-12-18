-- Prove2me | Definitions.hex_02.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizationEighthPowerExistsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizationEighthPowerExistsStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T22:45:44.509608+00:00
-- url     : https://prove2.me/theorems/0271ef58-fc65-5a41-a5ec-0ae251113565
-- title:
--   Uniformization Eighth Power Exists Statement
-- statement:
--   Definitions and structural lemmas for Uniformization Eighth Power Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformizationEighthPowerExistsStatement.lean

import Mathlib
import Definitions.hex_bb.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizationEighthPowerExists
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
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


