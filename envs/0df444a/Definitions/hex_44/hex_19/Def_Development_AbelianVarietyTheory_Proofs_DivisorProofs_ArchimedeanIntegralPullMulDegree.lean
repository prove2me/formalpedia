-- Prove2me | Definitions.hex_44.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanIntegralPullMulDegree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanIntegralPullMulDegree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:34:39.062505+00:00
-- url     : https://prove2.me/theorems/441937f5-afc5-5ee3-991e-0bcacb756a8e
-- title:
--   Archimedean Integral Pull Mul Degree
-- statement:
--   Definitions and structural lemmas for Archimedean Integral Pull Mul Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanIntegralPullMulDegree.lean

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnLogNorm
import Definitions.hex_87.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenEtaleChartCoveringComplexPoints
import Definitions.hex_7f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartOverProperClosedEqZero
import Definitions.hex_c3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartPreimageOfFiniteLiftedChartCovering
import Definitions.hex_97.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensityPullbackWeightInLiftedChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
open MeasureTheory GlobalTheory.Points
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ArchPull
open Set
end GlobalTheory.ArchPull


