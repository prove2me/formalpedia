-- Prove2me | Definitions.hex_cc.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSncCoordinatesComplexPointSmoothVariety
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSncCoordinatesComplexPointSmoothVariety
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:41:22.598727+00:00
-- url     : https://prove2.me/theorems/cce8e3da-0d6c-5694-acd6-dd1106e1b285
-- title:
--   Exists Snc Coordinates Complex Point Smooth Variety
-- statement:
--   Definitions and structural lemmas for Exists Snc Coordinates Complex Point Smooth Variety, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSncCoordinatesComplexPointSmoothVariety.lean

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_87.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexPointDerivationSeparatingParamsCharStatement
import Definitions.hex_7e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointDerivationAffineOpenEqFderivEtaleChartStatement
import Definitions.hex_4e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleChartHolomorphicCoordinateChangeStatement
import Definitions.hex_74.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompleteHolomorphicCoordinatesIndependentDiffereStatement
import Definitions.hex_55.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexPointMemClosedIffFactorVanishesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory
namespace SncChart
end SncChart
end GlobalTheory


