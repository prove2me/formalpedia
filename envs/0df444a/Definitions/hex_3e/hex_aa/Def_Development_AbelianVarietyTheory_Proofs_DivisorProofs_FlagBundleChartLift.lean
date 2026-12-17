-- Prove2me | Definitions.hex_3e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChartLift
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChartLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:59:08.733248+00:00
-- url     : https://prove2.me/theorems/3eaa69a8-02c9-51c4-b1f6-d684fd3175af
-- title:
--   Flag Bundle Chart Lift
-- statement:
--   Definitions and structural lemmas for Flag Bundle Chart Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChartLift.lean

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_45.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniREqUni
import Definitions.hex_1d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartLe
import Definitions.hex_fc.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleAffinePolynomialCoordsStatement
import Definitions.hex_1d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChartLiftAltBis
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCellFrameOfSpans
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
noncomputable section


