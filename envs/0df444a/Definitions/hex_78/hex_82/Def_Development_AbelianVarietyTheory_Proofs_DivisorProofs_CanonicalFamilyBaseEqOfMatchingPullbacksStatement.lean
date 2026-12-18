-- Prove2me | Definitions.hex_78.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyBaseEqOfMatchingPullbacksStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyBaseEqOfMatchingPullbacksStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T01:42:00.29951+00:00
-- url     : https://prove2.me/theorems/78823664-7ead-5394-8861-060293aa62c3
-- title:
--   Canonical Family Base Eq Of Matching Pullbacks Statement
-- statement:
--   Definitions and structural lemmas for Canonical Family Base Eq Of Matching Pullbacks Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalFamilyBaseEqOfMatchingPullbacksStatement.lean

import Mathlib
import Definitions.hex_c5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyBaseEqOfMatchingPullbacks
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


