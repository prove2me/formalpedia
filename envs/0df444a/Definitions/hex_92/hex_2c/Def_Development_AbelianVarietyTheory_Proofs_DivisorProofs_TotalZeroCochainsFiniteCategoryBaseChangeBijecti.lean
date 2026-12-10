-- Prove2me | Definitions.hex_92.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalZeroCochainsFiniteCategoryBaseChangeBijecti
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalZeroCochainsFiniteCategoryBaseChangeBijecti
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T06:36:10.15728+00:00
-- url     : https://prove2.me/theorems/922c6890-95df-5624-a3b8-207ec1d02464
-- title:
--   Total Zero Cochains Finite Category Base Change Bijecti
-- statement:
--   Definitions and structural lemmas for Total Zero Cochains Finite Category Base Change Bijecti, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TotalZeroCochainsFiniteCategoryBaseChangeBijecti.lean

import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsPullForm
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_33.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftSemiPiBijective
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


