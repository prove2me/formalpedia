-- Prove2me | Definitions.hex_18.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparablePointSmoothLocalRingOpen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparablePointSmoothLocalRingOpen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:56:37.500943+00:00
-- url     : https://prove2.me/theorems/187fe013-8078-5cec-a4b3-8591f88c1948
-- title:
--   Exists Separable Point Smooth Local Ring Open
-- statement:
--   Definitions and structural lemmas for Exists Separable Point Smooth Local Ring Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparablePointSmoothLocalRingOpen.lean

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_93.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletionPointClosedPointMemOfSmooth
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
namespace GlobalTheory.Mum
end GlobalTheory.Mum


