-- Prove2me | Definitions.hex_a0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionRefineFinerBasisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionRefineFinerBasisStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T11:00:21.340456+00:00
-- url     : https://prove2.me/theorems/a0a54e2e-dbc0-5eff-95f7-8f2dff3c9fa2
-- title:
--   Line Bundle Lift Obstruction Refine Finer Basis Statement
-- statement:
--   Definitions and structural lemmas for Line Bundle Lift Obstruction Refine Finer Basis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleLiftObstructionRefineFinerBasisStatement.lean

import Mathlib
import Definitions.hex_7d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLiftObstructionRefineFinerBasis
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


