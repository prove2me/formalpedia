-- Prove2me | Definitions.hex_40.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprRealCurveFormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprRealCurveFormStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T19:25:16.347704+00:00
-- url     : https://prove2.me/theorems/406cfaab-177a-503a-b60f-9842cda8bd16
-- title:
--   Repr Real Curve Form Statement
-- statement:
--   Definitions and structural lemmas for Repr Real Curve Form Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReprRealCurveFormStatement.lean

import Mathlib
import Definitions.hex_fc.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReprRealCurveForm
import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar BottChern ArRing ArChow HolAtlas Alt IsType IsReal dens chPart tdPart hermMat eval₂ bas relCot dRel IsRelAcyclic IsGenSmooth)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder


