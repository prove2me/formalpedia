-- Prove2me | Definitions.hex_7a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineFrobeniusSemilinearBijectiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineFrobeniusSemilinearBijectiveStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T04:58:54.998496+00:00
-- url     : https://prove2.me/theorems/7a8f3ffa-56c8-590c-a736-df6546047e05
-- title:
--   Crystalline Frobenius Semilinear Bijective Statement
-- statement:
--   Definitions and structural lemmas for Crystalline Frobenius Semilinear Bijective Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineFrobeniusSemilinearBijectiveStatement.lean

import Mathlib
import Definitions.hex_c5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineFrobeniusSemilinearBijective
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


