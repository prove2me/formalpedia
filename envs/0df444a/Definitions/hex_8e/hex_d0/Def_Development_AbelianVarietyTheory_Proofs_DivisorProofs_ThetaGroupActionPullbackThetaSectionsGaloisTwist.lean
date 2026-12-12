-- Prove2me | Definitions.hex_8e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGroupActionPullbackThetaSectionsGaloisTwist
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGroupActionPullbackThetaSectionsGaloisTwist
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:12:50.286649+00:00
-- url     : https://prove2.me/theorems/8ed0fdad-fa9d-5a5f-a874-caa29cbf55fc
-- title:
--   Theta Group Action Pullback Theta Sections Galois Twist
-- statement:
--   Definitions and structural lemmas for Theta Group Action Pullback Theta Sections Galois Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaGroupActionPullbackThetaSectionsGaloisTwist.lean

import Mathlib
import Definitions.hex_14.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenCastIsGen
import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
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
open GlobalTheory.Mum GlobalTheory.Mum.Conj
namespace GlobalTheory.Mum.Conj
variable {R : Type} [CommRing R] [IsDomain R]
end GlobalTheory.Mum.Conj


