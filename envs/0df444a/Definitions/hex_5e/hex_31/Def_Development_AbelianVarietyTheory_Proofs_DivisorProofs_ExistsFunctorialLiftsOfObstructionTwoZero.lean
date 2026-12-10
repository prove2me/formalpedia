-- Prove2me | Definitions.hex_5e.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFunctorialLiftsOfObstructionTwoZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFunctorialLiftsOfObstructionTwoZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T11:46:49.355368+00:00
-- url     : https://prove2.me/theorems/5e314856-0b39-5513-b369-ba19ec982a5c
-- title:
--   Exists Functorial Lifts Of Obstruction Two Zero
-- statement:
--   Definitions and structural lemmas for Exists Functorial Lifts Of Obstruction Two Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFunctorialLiftsOfObstructionTwoZero.lean

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLiftsSqZeroClassifiedByDifferentials
import Definitions.hex_f7.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearLiftOfProjective
import Definitions.hex_1c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulEqZeroOfMemMap
import Definitions.hex_58.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDefectCoboundaryOfObstructionClassZeroStatement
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
set_option autoImplicit false
namespace GlobalTheory.Obs
end GlobalTheory.Obs


