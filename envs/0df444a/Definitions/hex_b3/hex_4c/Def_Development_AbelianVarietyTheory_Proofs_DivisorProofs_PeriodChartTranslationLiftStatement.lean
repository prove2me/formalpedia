-- Prove2me | Definitions.hex_b3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartTranslationLiftStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartTranslationLiftStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T19:27:56.340293+00:00
-- url     : https://prove2.me/theorems/b34cfc73-1be8-562b-be42-b4e311be1430
-- title:
--   Period Chart Translation Lift Statement
-- statement:
--   Definitions and structural lemmas for Period Chart Translation Lift Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartTranslationLiftStatement.lean

import Mathlib
import Definitions.hex_1e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartTranslationLift
import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_9b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactUnitPair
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
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar hermMat eval₂ bas relCot dRel IsRelAcyclic)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder


