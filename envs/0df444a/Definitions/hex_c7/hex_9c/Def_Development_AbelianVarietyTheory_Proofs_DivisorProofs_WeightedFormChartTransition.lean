-- Prove2me | Definitions.hex_c7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedFormChartTransition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedFormChartTransition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:16:18.009725+00:00
-- url     : https://prove2.me/theorems/c79cecf6-1a53-5c83-8faf-7da23f541cb3
-- title:
--   Weighted Form Chart Transition
-- statement:
--   Definitions and structural lemmas for Weighted Form Chart Transition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightedFormChartTransition.lean

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatrixIsForm
import Definitions.hex_2e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFormTransitionCompatibleStatement
import Definitions.hex_4a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexHessianAdjugateDivergenceFreeStatement
import Definitions.hex_11.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityGlueingUnderTransition
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.MixDens
end GlobalTheory.MixDens


