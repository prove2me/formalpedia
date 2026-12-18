-- Prove2me | Definitions.hex_00.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyModuliOfRankZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyModuliOfRankZeroStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T00:24:50.039913+00:00
-- url     : https://prove2.me/theorems/000dda3c-f47e-5d8b-9558-79d5be29b70f
-- title:
--   Nonempty Moduli Of Rank Zero Statement
-- statement:
--   Definitions and structural lemmas for Nonempty Moduli Of Rank Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyModuliOfRankZeroStatement.lean

import Mathlib
import Definitions.hex_05.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyModuliOfRankZero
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


