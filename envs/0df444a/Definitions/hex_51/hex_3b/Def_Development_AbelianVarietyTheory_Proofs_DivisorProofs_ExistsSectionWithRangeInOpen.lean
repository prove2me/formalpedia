-- Prove2me | Definitions.hex_51.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionWithRangeInOpen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionWithRangeInOpen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:19:01.750717+00:00
-- url     : https://prove2.me/theorems/513b3120-1b72-5afa-b5fd-70de6fd1d4e2
-- title:
--   Exists Section With Range In Open
-- statement:
--   Definitions and structural lemmas for Exists Section With Range In Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionWithRangeInOpen.lean

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSectionOfTransversal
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
namespace GlobalTheory.HenselLift
end GlobalTheory.HenselLift


