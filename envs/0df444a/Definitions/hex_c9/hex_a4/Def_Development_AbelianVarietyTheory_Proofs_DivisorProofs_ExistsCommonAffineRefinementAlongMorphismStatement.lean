-- Prove2me | Definitions.hex_c9.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonAffineRefinementAlongMorphismStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonAffineRefinementAlongMorphismStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:38:02.979681+00:00
-- url     : https://prove2.me/theorems/c9a4c649-2b05-5a18-8acf-f43c4dc8f920
-- title:
--   Exists Common Affine Refinement Along Morphism Statement
-- statement:
--   Definitions and structural lemmas for Exists Common Affine Refinement Along Morphism Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonAffineRefinementAlongMorphismStatement.lean

import Mathlib
import Definitions.hex_da.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonAffineRefinementAlongMorphism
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


