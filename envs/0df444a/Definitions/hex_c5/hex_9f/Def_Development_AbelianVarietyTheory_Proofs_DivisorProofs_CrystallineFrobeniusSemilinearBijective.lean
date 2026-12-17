-- Prove2me | Definitions.hex_c5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineFrobeniusSemilinearBijective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineFrobeniusSemilinearBijective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T04:24:20.914628+00:00
-- url     : https://prove2.me/theorems/c59f665a-7995-5301-a0f0-d49b9b46ee62
-- title:
--   Crystalline Frobenius Semilinear Bijective
-- statement:
--   Definitions and structural lemmas for Crystalline Frobenius Semilinear Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineFrobeniusSemilinearBijective.lean

import Mathlib
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsPullForm
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_db.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineSmoothLiftOfRelations
import Definitions.hex_13.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperCohomologyFlatBaseChangeStatement
import Definitions.hex_fa.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftBaseChangeBijectiveLinearEquivSquareUnivStatement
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
namespace GlobalTheory.CrysFlatBC
open GlobalTheory.SmoothLift
end GlobalTheory.CrysFlatBC


