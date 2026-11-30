-- Prove2me | Definitions.hex_a0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedLineBundleIsoCocycleIdentityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedLineBundleIsoCocycleIdentityStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:52:34.988608+00:00
-- url     : https://prove2.me/theorems/a03d65bf-937b-500b-9ffe-0e285e4c3421
-- title:
--   Normalised Line Bundle Iso Cocycle Identity Statement
-- statement:
--   Definitions and structural lemmas for Normalised Line Bundle Iso Cocycle Identity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedLineBundleIsoCocycleIdentityStatement.lean

import Mathlib
import Definitions.hex_2e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedLineBundleIsoCocycleIdentity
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


