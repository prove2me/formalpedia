-- Prove2me | Definitions.hex_3a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyBaseInjectionsAgreeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyBaseInjectionsAgreeStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T02:33:41.754677+00:00
-- url     : https://prove2.me/theorems/3a55fe86-276b-5c52-b033-68553a4b8ebb
-- title:
--   Canonical Family Base Injections Agree Statement
-- statement:
--   Definitions and structural lemmas for Canonical Family Base Injections Agree Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalFamilyBaseInjectionsAgreeStatement.lean

import Mathlib
import Definitions.hex_19.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyBaseInjectionsAgree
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


