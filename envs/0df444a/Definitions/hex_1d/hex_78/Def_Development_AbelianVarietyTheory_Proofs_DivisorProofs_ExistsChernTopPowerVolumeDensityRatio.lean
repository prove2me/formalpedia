-- Prove2me | Definitions.hex_1d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChernTopPowerVolumeDensityRatio
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChernTopPowerVolumeDensityRatio
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:34:32.410381+00:00
-- url     : https://prove2.me/theorems/1d780be6-b015-5b06-856c-f7173f054222
-- title:
--   Exists Chern Top Power Volume Density Ratio
-- statement:
--   Definitions and structural lemmas for Exists Chern Top Power Volume Density Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChernTopPowerVolumeDensityRatio.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_a0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnComplexHessianOfContDiffOnTwo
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
open GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CechPic
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ENNReal
namespace GlobalTheory.HSAmp
end GlobalTheory.HSAmp


