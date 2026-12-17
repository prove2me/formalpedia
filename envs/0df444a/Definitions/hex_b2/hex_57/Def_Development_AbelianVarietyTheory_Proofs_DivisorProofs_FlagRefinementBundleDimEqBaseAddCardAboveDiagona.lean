-- Prove2me | Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagRefinementBundleDimEqBaseAddCardAboveDiagona
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagRefinementBundleDimEqBaseAddCardAboveDiagona
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:09:50.360367+00:00
-- url     : https://prove2.me/theorems/b25776ab-2aa3-5d13-a576-9c3b4fd7ebe1
-- title:
--   Flag Refinement Bundle Dim Eq Base Add Card Above Diagona
-- statement:
--   Definitions and structural lemmas for Flag Refinement Bundle Dim Eq Base Add Card Above Diagona, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagRefinementBundleDimEqBaseAddCardAboveDiagona.lean

import Mathlib
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothOfAlgClosedUnif
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFunctionFieldMapFullFlagGenericPoint
import Definitions.hex_44.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagBundleFunctionFieldMapDominatesLocalRing
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunctionFieldIntegralModelExistsIsHomOfMapLocalR
import Definitions.hex_75.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagBundleMorphismBearsFlagsOfGeneric
import Definitions.hex_0b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagBundleMorphismBijectiveFieldPoints
import Definitions.hex_84.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIsoOfBijectiveGeomPointsSmoothProjCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical
noncomputable section
namespace GlobalTheory.FlagCell2.Dim
end GlobalTheory.FlagCell2.Dim


