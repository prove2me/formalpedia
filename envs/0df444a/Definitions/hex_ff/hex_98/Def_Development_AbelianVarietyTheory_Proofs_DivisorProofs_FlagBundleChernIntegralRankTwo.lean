-- Prove2me | Definitions.hex_ff.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralRankTwo
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralRankTwo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:32:00.762894+00:00
-- url     : https://prove2.me/theorems/ff9824a6-9b7c-5542-9b0c-61d4a6771ced
-- title:
--   Flag Bundle Chern Integral Rank Two
-- statement:
--   Definitions and structural lemmas for Flag Bundle Chern Integral Rank Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleChernIntegralRankTwo.lean

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_8e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsForm
import Definitions.hex_94.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnCosSq
import Definitions.hex_83.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleCurvatureAtPointStatement
import Definitions.hex_6b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalDensityBoundNearPointStatement
import Definitions.hex_c5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoLintegralPoissonKernelBoundaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LineCos
section General
open ReciprocityTheory.L2DbarEstimates (V)
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
end General
end GlobalTheory.LineCos


