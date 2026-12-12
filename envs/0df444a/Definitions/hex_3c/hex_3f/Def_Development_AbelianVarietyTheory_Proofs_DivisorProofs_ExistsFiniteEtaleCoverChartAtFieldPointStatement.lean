-- Prove2me | Definitions.hex_3c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleCoverChartAtFieldPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleCoverChartAtFieldPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:28:24.929119+00:00
-- url     : https://prove2.me/theorems/3c3f3ebc-9365-5196-b89d-133c39ed3b08
-- title:
--   Exists Finite Etale Cover Chart At Field Point Statement
-- statement:
--   Definitions and structural lemmas for Exists Finite Etale Cover Chart At Field Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteEtaleCoverChartAtFieldPointStatement.lean

import Mathlib
import Definitions.hex_3a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleCoverChartAtFieldPoint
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


