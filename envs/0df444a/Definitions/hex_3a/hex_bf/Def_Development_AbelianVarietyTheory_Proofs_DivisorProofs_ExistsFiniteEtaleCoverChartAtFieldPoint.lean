-- Prove2me | Definitions.hex_3a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleCoverChartAtFieldPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleCoverChartAtFieldPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:54:36.980625+00:00
-- url     : https://prove2.me/theorems/3abf1a4b-59f5-5bb7-b184-1e4a457b08c6
-- title:
--   Exists Finite Etale Cover Chart At Field Point
-- statement:
--   Definitions and structural lemmas for Exists Finite Etale Cover Chart At Field Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteEtaleCoverChartAtFieldPoint.lean

import Mathlib
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_02.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartFiniteEtaleCoverGenericPoint
import Definitions.hex_87.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsIntegrallyClosedQuotientOfMemMinimalPrimes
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
noncomputable section
namespace GlobalTheory.Poinc.ChartAt
end GlobalTheory.Poinc.ChartAt


