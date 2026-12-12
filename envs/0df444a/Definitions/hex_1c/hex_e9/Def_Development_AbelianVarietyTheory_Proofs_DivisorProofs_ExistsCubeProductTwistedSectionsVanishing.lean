-- Prove2me | Definitions.hex_1c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubeProductTwistedSectionsVanishing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubeProductTwistedSectionsVanishing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:56:05.460267+00:00
-- url     : https://prove2.me/theorems/1ce9c472-354f-5b50-853e-29c669f8bc8a
-- title:
--   Exists Cube Product Twisted Sections Vanishing
-- statement:
--   Definitions and structural lemmas for Exists Cube Product Twisted Sections Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCubeProductTwistedSectionsVanishing.lean

import Mathlib
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.TwFam
namespace GlobalTheory.TwFam
end GlobalTheory.TwFam


