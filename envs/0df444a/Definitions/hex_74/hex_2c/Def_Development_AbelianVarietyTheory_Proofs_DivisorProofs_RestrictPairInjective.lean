-- Prove2me | Definitions.hex_74.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictPairInjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictPairInjective
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T08:36:57.745069+00:00
-- url     : https://prove2.me/theorems/742c803a-8f54-5dc7-9006-085de52c1e1d
-- title:
--   Restrict Pair Injective
-- statement:
--   Definitions and structural lemmas for Restrict Pair Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictPairInjective.lean

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_4d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyRestrictBasisExtendedBijective
import Definitions.hex_1e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPairRestrictBaseChangeBijective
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LBObs.PairInj
end GlobalTheory.LBObs.PairInj


