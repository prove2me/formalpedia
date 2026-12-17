-- Prove2me | Definitions.hex_d8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedImmersionChartInjectiveDerivativeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedImmersionChartInjectiveDerivativeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:38:48.013478+00:00
-- url     : https://prove2.me/theorems/d84bf032-91c2-50c0-a6f8-e0bccb3ddad0
-- title:
--   Closed Immersion Chart Injective Derivative Statement
-- statement:
--   Definitions and structural lemmas for Closed Immersion Chart Injective Derivative Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedImmersionChartInjectiveDerivativeStatement.lean

import Mathlib
import Definitions.hex_ef.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedImmersionChartInjectiveDerivative
import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_62.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernRealClosedStatement
import Definitions.hex_27.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPullback
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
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
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar hermMat eval₂ bas relCot dRel IsRelAcyclic)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
open GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernTop GlobalTheory.Points
open scoped ComplexConjugate


