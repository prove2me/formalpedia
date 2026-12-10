-- Prove2me | Definitions.hex_01.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffinePairLiftsGlueToMorphismOfLiftsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffinePairLiftsGlueToMorphismOfLiftsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T08:34:31.708584+00:00
-- url     : https://prove2.me/theorems/01cf0963-4e9b-5a38-85af-b5eb595993af
-- title:
--   Affine Pair Lifts Glue To Morphism Of Lifts Statement
-- statement:
--   Definitions and structural lemmas for Affine Pair Lifts Glue To Morphism Of Lifts Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffinePairLiftsGlueToMorphismOfLiftsStatement.lean

import Mathlib
import Definitions.hex_58.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffinePairLiftsGlueToMorphismOfLifts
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


