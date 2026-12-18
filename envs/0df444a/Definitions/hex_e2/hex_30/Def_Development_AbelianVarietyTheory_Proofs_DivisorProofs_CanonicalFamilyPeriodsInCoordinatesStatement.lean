-- Prove2me | Definitions.hex_e2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyPeriodsInCoordinatesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyPeriodsInCoordinatesStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:11:43.984239+00:00
-- url     : https://prove2.me/theorems/e230a866-5f9d-57fd-b782-1869f65434ef
-- title:
--   Canonical Family Periods In Coordinates Statement
-- statement:
--   Definitions and structural lemmas for Canonical Family Periods In Coordinates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalFamilyPeriodsInCoordinatesStatement.lean

import Mathlib
import Definitions.hex_3c.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyPeriodsInCoordinates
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


