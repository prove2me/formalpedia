-- Prove2me | Definitions.hex_9b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlowupChartIdealSheafEqSpanMonomialStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlowupChartIdealSheafEqSpanMonomialStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:54:08.458834+00:00
-- url     : https://prove2.me/theorems/9bf9a4bc-7ac5-5f69-bec3-c4ab6032f369
-- title:
--   Blowup Chart Ideal Sheaf Eq Span Monomial Statement
-- statement:
--   Definitions and structural lemmas for Blowup Chart Ideal Sheaf Eq Span Monomial Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlowupChartIdealSheafEqSpanMonomialStatement.lean

import Mathlib
import Definitions.hex_2d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlowupChartIdealSheafEqSpanMonomial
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


