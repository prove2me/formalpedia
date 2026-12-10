-- Prove2me | Definitions.hex_19.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDifferenceDerivationOfLiftsAddSwapUniqueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDifferenceDerivationOfLiftsAddSwapUniqueStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T05:53:42.100338+00:00
-- url     : https://prove2.me/theorems/1962edbc-05f0-5ab1-846b-944d00abfa4c
-- title:
--   Is Difference Derivation Of Lifts Add Swap Unique Statement
-- statement:
--   Definitions and structural lemmas for Is Difference Derivation Of Lifts Add Swap Unique Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsDifferenceDerivationOfLiftsAddSwapUniqueStatement.lean

import Mathlib
import Definitions.hex_c8.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDifferenceDerivationOfLiftsAddSwapUnique
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
attribute [local instance] Over.cartesianMonoidalCategory


