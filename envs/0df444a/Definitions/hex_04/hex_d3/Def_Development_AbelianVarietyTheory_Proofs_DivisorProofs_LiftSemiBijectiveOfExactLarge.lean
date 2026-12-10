-- Prove2me | Definitions.hex_04.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftSemiBijectiveOfExactLarge
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftSemiBijectiveOfExactLarge
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T05:02:27.213821+00:00
-- url     : https://prove2.me/theorems/04d31213-563b-5db9-a53b-23c3696cd849
-- title:
--   Lift Semi Bijective Of Exact Large
-- statement:
--   Definitions and structural lemmas for Lift Semi Bijective Of Exact Large, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftSemiBijectiveOfExactLarge.lean

import Mathlib
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsPullForm
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.FlatKerLarge
end GlobalTheory.FlatKerLarge


