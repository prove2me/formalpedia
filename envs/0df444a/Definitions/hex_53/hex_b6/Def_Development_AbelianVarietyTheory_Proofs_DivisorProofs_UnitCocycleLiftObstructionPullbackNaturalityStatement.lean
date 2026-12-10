-- Prove2me | Definitions.hex_53.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitCocycleLiftObstructionPullbackNaturalityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitCocycleLiftObstructionPullbackNaturalityStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T08:32:37.912705+00:00
-- url     : https://prove2.me/theorems/53b6928b-f37d-577a-95e6-b5206f10efe4
-- title:
--   Unit Cocycle Lift Obstruction Pullback Naturality Statement
-- statement:
--   Definitions and structural lemmas for Unit Cocycle Lift Obstruction Pullback Naturality Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitCocycleLiftObstructionPullbackNaturalityStatement.lean

import Mathlib
import Definitions.hex_fb.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitCocycleLiftObstructionPullbackNaturality
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory


