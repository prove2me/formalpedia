-- Prove2me | Definitions.hex_58.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionEqOfCohomologousStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionEqOfCohomologousStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T12:14:17.263705+00:00
-- url     : https://prove2.me/theorems/5831545d-50de-51db-848f-d8cc6f3a3a55
-- title:
--   Line Bundle Lift Obstruction Eq Of Cohomologous Statement
-- statement:
--   Definitions and structural lemmas for Line Bundle Lift Obstruction Eq Of Cohomologous Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleLiftObstructionEqOfCohomologousStatement.lean

import Mathlib
import Definitions.hex_5e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionEqOfCohomologous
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


