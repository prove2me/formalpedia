-- Prove2me | Definitions.hex_86.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackPowersCartesianGroupSquareStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackPowersCartesianGroupSquareStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:55:40.514764+00:00
-- url     : https://prove2.me/theorems/86c63976-c262-5652-9024-e1ef4af85004
-- title:
--   Is Pullback Powers Cartesian Group Square Statement
-- statement:
--   Definitions and structural lemmas for Is Pullback Powers Cartesian Group Square Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullbackPowersCartesianGroupSquareStatement.lean

import Mathlib
import Definitions.hex_f4.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackPowersCartesianGroupSquare
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_3a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIntegralOfTorsion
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


