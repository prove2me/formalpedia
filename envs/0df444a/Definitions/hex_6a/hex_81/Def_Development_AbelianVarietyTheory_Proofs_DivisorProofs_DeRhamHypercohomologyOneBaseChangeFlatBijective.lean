-- Prove2me | Definitions.hex_6a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHypercohomologyOneBaseChangeFlatBijective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHypercohomologyOneBaseChangeFlatBijective
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T12:21:14.993485+00:00
-- url     : https://prove2.me/theorems/6a81c426-206a-549b-94b3-6e5cbbe30c5d
-- title:
--   De Rham Hypercohomology One Base Change Flat Bijective
-- statement:
--   Definitions and structural lemmas for De Rham Hypercohomology One Base Change Flat Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamHypercohomologyOneBaseChangeFlatBijective.lean

import Mathlib
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsPullForm
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_14.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftSemiBijectiveOfExactCokernel
import Definitions.hex_26.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestSide
import Definitions.hex_1a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalZeroCochainsFiniteCategoryBaseChangeBijectiStatement
import Definitions.hex_f0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalOneCochainsBaseChangeBijectiveFiniteCategorStatement
import Definitions.hex_68.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalTwoCochainsFiniteCategoryBaseChangeBijectivStatement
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
namespace GlobalTheory
end GlobalTheory


