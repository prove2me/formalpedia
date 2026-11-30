-- Prove2me | Definitions.hex_2e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedLineBundleIsoCocycleIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedLineBundleIsoCocycleIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:45:12.224143+00:00
-- url     : https://prove2.me/theorems/2e0153b7-89bb-5e38-9570-c45b8c38be6c
-- title:
--   Normalised Line Bundle Iso Cocycle Identity
-- statement:
--   Definitions and structural lemmas for Normalised Line Bundle Iso Cocycle Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedLineBundleIsoCocycleIdentity.lean

import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.PicGlue Opposite
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PicGlue
end GlobalTheory.PicGlue


