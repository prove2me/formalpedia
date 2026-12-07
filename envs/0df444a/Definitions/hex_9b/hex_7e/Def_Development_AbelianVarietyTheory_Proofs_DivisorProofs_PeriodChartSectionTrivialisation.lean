-- Prove2me | Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartSectionTrivialisation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartSectionTrivialisation
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T19:29:30.520719+00:00
-- url     : https://prove2.me/theorems/9b7ece9c-7365-5a17-8d2c-1c68c83b9968
-- title:
--   Period Chart Section Trivialisation
-- statement:
--   Definitions and structural lemmas for Period Chart Section Trivialisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartSectionTrivialisation.lean

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_9b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactUnitPair
import Definitions.hex_7a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTranslationSectionSumStatement
import Definitions.hex_b3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartTranslationLiftStatement
import Definitions.hex_9c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsHolToPrecomp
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
namespace GlobalTheory.RelCotAb
end GlobalTheory.RelCotAb


