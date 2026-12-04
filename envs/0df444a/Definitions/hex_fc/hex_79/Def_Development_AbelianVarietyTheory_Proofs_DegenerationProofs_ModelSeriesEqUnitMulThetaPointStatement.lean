-- Prove2me | Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelSeriesEqUnitMulThetaPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelSeriesEqUnitMulThetaPointStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T09:42:13.24684+00:00
-- url     : https://prove2.me/theorems/fc79c03e-4b28-5d36-b978-ff509cd6382a
-- title:
--   Model Series Eq Unit Mul Theta Point Statement
-- statement:
--   Definitions and structural lemmas for Model Series Eq Unit Mul Theta Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ModelSeriesEqUnitMulThetaPointStatement.lean

import Mathlib
import Definitions.hex_d0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelSeriesEqUnitMulThetaPoint
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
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


