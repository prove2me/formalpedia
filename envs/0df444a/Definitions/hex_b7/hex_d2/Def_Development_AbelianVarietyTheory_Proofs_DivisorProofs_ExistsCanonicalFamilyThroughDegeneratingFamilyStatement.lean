-- Prove2me | Definitions.hex_b7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCanonicalFamilyThroughDegeneratingFamilyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCanonicalFamilyThroughDegeneratingFamilyStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T05:10:09.038292+00:00
-- url     : https://prove2.me/theorems/b7d2bf09-678e-5d82-a208-a2e2173b7949
-- title:
--   Exists Canonical Family Through Degenerating Family Statement
-- statement:
--   Definitions and structural lemmas for Exists Canonical Family Through Degenerating Family Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCanonicalFamilyThroughDegeneratingFamilyStatement.lean

import Mathlib
import Definitions.hex_09.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCanonicalFamilyThroughDegeneratingFamily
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


