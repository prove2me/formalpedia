-- Prove2me | Definitions.hex_c0.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegeneratingMonomialFamilyAlgClosedResidueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegeneratingMonomialFamilyAlgClosedResidueStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T02:42:40.093218+00:00
-- url     : https://prove2.me/theorems/c0297cfe-53d2-586f-a667-f5cabe1ac93e
-- title:
--   Exists Degenerating Monomial Family Alg Closed Residue Statement
-- statement:
--   Definitions and structural lemmas for Exists Degenerating Monomial Family Alg Closed Residue Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDegeneratingMonomialFamilyAlgClosedResidueStatement.lean

import Mathlib
import Definitions.hex_72.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegeneratingMonomialFamilyAlgClosedResidue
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


