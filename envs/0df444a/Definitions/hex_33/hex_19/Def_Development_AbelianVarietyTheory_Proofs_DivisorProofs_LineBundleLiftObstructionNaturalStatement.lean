-- Prove2me | Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionNaturalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionNaturalStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-11T06:23:05.268478+00:00
-- url     : https://prove2.me/theorems/33197701-0429-57f9-8996-46fcb0c51f12
-- title:
--   Line Bundle Lift Obstruction Natural Statement
-- statement:
--   Definitions and structural lemmas for Line Bundle Lift Obstruction Natural Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleLiftObstructionNaturalStatement.lean

import Mathlib
import Definitions.hex_42.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionNatural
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


