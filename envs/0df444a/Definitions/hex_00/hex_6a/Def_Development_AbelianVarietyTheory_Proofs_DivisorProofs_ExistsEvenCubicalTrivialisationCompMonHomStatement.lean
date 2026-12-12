-- Prove2me | Definitions.hex_00.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicalTrivialisationCompMonHomStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicalTrivialisationCompMonHomStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:27:10.389292+00:00
-- url     : https://prove2.me/theorems/006a2ecf-f6df-51ef-bc4d-53c6a5628bba
-- title:
--   Exists Even Cubical Trivialisation Comp Mon Hom Statement
-- statement:
--   Definitions and structural lemmas for Exists Even Cubical Trivialisation Comp Mon Hom Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenCubicalTrivialisationCompMonHomStatement.lean

import Mathlib
import Definitions.hex_11.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicalTrivialisationCompMonHom
import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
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


