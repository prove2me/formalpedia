-- Prove2me | Definitions.hex_59.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitKillingSquareTripleFibreCocycleMulTwoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitKillingSquareTripleFibreCocycleMulTwoStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:26:27.940097+00:00
-- url     : https://prove2.me/theorems/590ae1db-f670-5b2c-b38c-bc73d3c5fd62
-- title:
--   Exists Unit Killing Square Triple Fibre Cocycle Mul Two Statement
-- statement:
--   Definitions and structural lemmas for Exists Unit Killing Square Triple Fibre Cocycle Mul Two Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitKillingSquareTripleFibreCocycleMulTwoStatement.lean

import Mathlib
import Definitions.hex_21.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitKillingSquareTripleFibreCocycleMulTwo
import Definitions.hex_e4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PolRoot
open GlobalTheory.LBDescent GlobalTheory.DescNorm


