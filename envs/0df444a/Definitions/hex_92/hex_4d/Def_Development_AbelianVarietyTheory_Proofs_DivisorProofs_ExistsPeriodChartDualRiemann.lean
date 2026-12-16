-- Prove2me | Definitions.hex_92.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodChartDualRiemann
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodChartDualRiemann
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:52:56.013784+00:00
-- url     : https://prove2.me/theorems/924d2401-5975-51e1-9d1b-61c28cdfcbb1
-- title:
--   Exists Period Chart Dual Riemann
-- statement:
--   Definitions and structural lemmas for Exists Period Chart Dual Riemann, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPeriodChartDualRiemann.lean

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_9a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqSucc
import Definitions.hex_c5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolToOfOpenImmersion
import Definitions.hex_db.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPeriodMapExistsStatement
import Definitions.hex_fa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannDataLinearChartStatement
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov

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
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat transl IsFactor IsMetric)
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Real CategoryTheory.Obj
open GlobalTheory GlobalTheory.TorsionForm
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PeriodChartExists
open GlobalTheory.TorsionForm
end GlobalTheory.PeriodChartExists


