-- Prove2me | Definitions.hex_b2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerDatumObjectComesFromBaseOfLinearPointsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerDatumObjectComesFromBaseOfLinearPointsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T02:27:08.785751+00:00
-- url     : https://prove2.me/theorems/b2631b76-edf7-5351-808c-d7da97ee4ccd
-- title:
--   Lower Datum Object Comes From Base Of Linear Points Statement
-- statement:
--   Definitions and structural lemmas for Lower Datum Object Comes From Base Of Linear Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerDatumObjectComesFromBaseOfLinearPointsStatement.lean

import Mathlib
import Definitions.hex_a5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerDatumObjectComesFromBaseOfLinearPoints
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


