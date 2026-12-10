-- Prove2me | Definitions.hex_a2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionPairPullbackStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionPairPullbackStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T10:26:31.110029+00:00
-- url     : https://prove2.me/theorems/a285825e-aee2-5d54-9ac7-1faefd5caba6
-- title:
--   Line Bundle Lift Obstruction Pair Pullback Statement
-- statement:
--   Definitions and structural lemmas for Line Bundle Lift Obstruction Pair Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleLiftObstructionPairPullbackStatement.lean

import Mathlib
import Definitions.hex_e4.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionPairPullback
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


