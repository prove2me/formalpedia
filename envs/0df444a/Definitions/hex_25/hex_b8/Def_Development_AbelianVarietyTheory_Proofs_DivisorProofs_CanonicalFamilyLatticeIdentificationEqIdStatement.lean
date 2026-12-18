-- Prove2me | Definitions.hex_25.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyLatticeIdentificationEqIdStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyLatticeIdentificationEqIdStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T01:13:37.46501+00:00
-- url     : https://prove2.me/theorems/25b888ef-2762-5f21-a86f-b5f53b27162d
-- title:
--   Canonical Family Lattice Identification Eq Id Statement
-- statement:
--   Definitions and structural lemmas for Canonical Family Lattice Identification Eq Id Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalFamilyLatticeIdentificationEqIdStatement.lean

import Mathlib
import Definitions.hex_fc.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyLatticeIdentificationEqId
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


