-- Prove2me | Definitions.hex_4d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitBasicOpenOfCoboundaryIdentityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitBasicOpenOfCoboundaryIdentityStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T06:32:19.129611+00:00
-- url     : https://prove2.me/theorems/4d156d1b-e137-543b-80f6-1ef2ff7bc49b
-- title:
--   Exists Unit Basic Open Of Coboundary Identity Statement
-- statement:
--   Definitions and structural lemmas for Exists Unit Basic Open Of Coboundary Identity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitBasicOpenOfCoboundaryIdentityStatement.lean

import Mathlib
import Definitions.hex_6c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitBasicOpenOfCoboundaryIdentity
import Definitions.hex_52.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LBDescent
open TensorProduct


