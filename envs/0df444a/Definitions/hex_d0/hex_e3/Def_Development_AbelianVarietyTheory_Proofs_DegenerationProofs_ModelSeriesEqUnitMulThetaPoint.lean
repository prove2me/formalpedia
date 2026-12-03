-- Prove2me | Definitions.hex_d0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelSeriesEqUnitMulThetaPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelSeriesEqUnitMulThetaPoint
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T09:12:01.45925+00:00
-- url     : https://prove2.me/theorems/d0e3b187-541e-57c7-adad-e215bf57612e
-- title:
--   Model Series Eq Unit Mul Theta Point
-- statement:
--   Definitions and structural lemmas for Model Series Eq Unit Mul Theta Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ModelSeriesEqUnitMulThetaPoint.lean

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_2d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsCoordPtFibre
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData
namespace GlobalTheory.ModelTheta
end GlobalTheory.ModelTheta


