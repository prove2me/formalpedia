-- Prove2me | Definitions.hex_fb.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRefinedDegenerationDataFiniteExtensionLiftStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRefinedDegenerationDataFiniteExtensionLiftStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:34:11.194483+00:00
-- url     : https://prove2.me/theorems/fb97b8c1-c05c-570a-9453-94dfe54171ac
-- title:
--   Exists Refined Degeneration Data Finite Extension Lift Statement
-- statement:
--   Definitions and structural lemmas for Exists Refined Degeneration Data Finite Extension Lift Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRefinedDegenerationDataFiniteExtensionLiftStatement.lean

import Mathlib
import Definitions.hex_67.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRefinedDegenerationDataFiniteExtensionLift
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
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


