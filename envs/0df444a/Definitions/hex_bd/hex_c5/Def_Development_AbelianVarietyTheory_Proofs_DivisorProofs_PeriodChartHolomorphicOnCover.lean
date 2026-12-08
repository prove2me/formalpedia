-- Prove2me | Definitions.hex_bd.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartHolomorphicOnCover
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartHolomorphicOnCover
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T02:22:00.785011+00:00
-- url     : https://prove2.me/theorems/bdc54399-5625-5b54-9285-5ef1829b7331
-- title:
--   Period Chart Holomorphic On Cover
-- statement:
--   Definitions and structural lemmas for Period Chart Holomorphic On Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartHolomorphicOnCover.lean

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_e8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOnPeriodChartCover
import Definitions.hex_12.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicChartSmooth
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat cov)
open GlobalTheory.CxForm (IsRegVar)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ComplexOrder
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
namespace GlobalTheory.PeriodChartOnto
end GlobalTheory.PeriodChartOnto


