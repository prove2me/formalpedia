-- Prove2me | Definitions.hex_bb.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartIdentificationsAgreeConstantTangentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartIdentificationsAgreeConstantTangentStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T00:22:00.073259+00:00
-- url     : https://prove2.me/theorems/bbb7e6d6-66b2-5809-8aab-910c70eba410
-- title:
--   Abelian Part Identifications Agree Constant Tangent Statement
-- statement:
--   Definitions and structural lemmas for Abelian Part Identifications Agree Constant Tangent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianPartIdentificationsAgreeConstantTangentStatement.lean

import Mathlib
import Definitions.hex_5a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartIdentificationsAgreeConstantTangent
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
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


