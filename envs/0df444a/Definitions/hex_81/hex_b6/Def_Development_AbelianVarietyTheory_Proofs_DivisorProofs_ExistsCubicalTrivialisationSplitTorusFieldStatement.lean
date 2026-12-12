-- Prove2me | Definitions.hex_81.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalTrivialisationSplitTorusFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalTrivialisationSplitTorusFieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:07:21.885503+00:00
-- url     : https://prove2.me/theorems/81b6e74c-d19e-5f92-ba7b-9b5c600e94c8
-- title:
--   Exists Cubical Trivialisation Split Torus Field Statement
-- statement:
--   Definitions and structural lemmas for Exists Cubical Trivialisation Split Torus Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCubicalTrivialisationSplitTorusFieldStatement.lean

import Mathlib
import Definitions.hex_7c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalTrivialisationSplitTorusField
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


