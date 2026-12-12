-- Prove2me | Definitions.hex_5e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicalTrivTranslateOrderTwoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicalTrivTranslateOrderTwoStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:42:37.918986+00:00
-- url     : https://prove2.me/theorems/5e17a71e-238d-50f7-bbd0-2164d749958e
-- title:
--   Exists Even Cubical Triv Translate Order Two Statement
-- statement:
--   Definitions and structural lemmas for Exists Even Cubical Triv Translate Order Two Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenCubicalTrivTranslateOrderTwoStatement.lean

import Mathlib
import Definitions.hex_71.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicalTrivTranslateOrderTwo
import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_37.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SurjectiveCubeBaseChange
import Definitions.hex_b5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreUniformisationDataIsEvenCubicalOnClosedFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


