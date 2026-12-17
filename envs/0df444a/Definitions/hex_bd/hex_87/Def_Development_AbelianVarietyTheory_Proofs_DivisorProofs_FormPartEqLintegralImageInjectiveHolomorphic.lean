-- Prove2me | Definitions.hex_bd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormPartEqLintegralImageInjectiveHolomorphic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormPartEqLintegralImageInjectiveHolomorphic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:19:14.22912+00:00
-- url     : https://prove2.me/theorems/bd8752b0-e540-584c-8478-93dc471b4f74
-- title:
--   Form Part Eq Lintegral Image Injective Holomorphic
-- statement:
--   Definitions and structural lemmas for Form Part Eq Lintegral Image Injective Holomorphic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormPartEqLintegralImageInjectiveHolomorphic.lean

import Mathlib
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_f8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityPullbackEqNormSqDetMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical
set_option autoImplicit false
noncomputable section
open Function
namespace GlobalTheory.FlagCell2.ChangeOfVariables
end GlobalTheory.FlagCell2.ChangeOfVariables


