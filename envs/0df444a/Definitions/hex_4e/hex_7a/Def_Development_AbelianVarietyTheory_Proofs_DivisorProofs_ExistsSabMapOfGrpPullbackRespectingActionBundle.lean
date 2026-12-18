-- Prove2me | Definitions.hex_4e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSabMapOfGrpPullbackRespectingActionBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSabMapOfGrpPullbackRespectingActionBundle
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T00:05:21.58024+00:00
-- url     : https://prove2.me/theorems/4e7a36ab-72d9-53bd-b785-04fdfae88467
-- title:
--   Exists Sab Map Of Grp Pullback Respecting Action Bundle
-- statement:
--   Definitions and structural lemmas for Exists Sab Map Of Grp Pullback Respecting Action Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSabMapOfGrpPullbackRespectingActionBundle.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_0d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsPullCubicalOfIso
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UCanon.TriplePull
end GlobalTheory.UCanon.TriplePull


