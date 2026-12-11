-- Prove2me | Definitions.hex_3f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfFiniteEtaleOfExistsUniqueLift
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfFiniteEtaleOfExistsUniqueLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:21:24.008737+00:00
-- url     : https://prove2.me/theorems/3f46e8b6-d6e0-5c15-8875-f6fbdc2d2a84
-- title:
--   Is Iso Of Finite Etale Of Exists Unique Lift
-- statement:
--   Definitions and structural lemmas for Is Iso Of Finite Etale Of Exists Unique Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoOfFiniteEtaleOfExistsUniqueLift.lean

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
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


