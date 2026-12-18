-- Prove2me | Definitions.hex_9f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCoordinatesScalarMulSubfieldValuedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCoordinatesScalarMulSubfieldValuedStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T00:23:43.512054+00:00
-- url     : https://prove2.me/theorems/9fdbf10c-705f-5512-9d2a-79c7c2f0ff54
-- title:
--   Torsion Coordinates Scalar Mul Subfield Valued Statement
-- statement:
--   Definitions and structural lemmas for Torsion Coordinates Scalar Mul Subfield Valued Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionCoordinatesScalarMulSubfieldValuedStatement.lean

import Mathlib
import Definitions.hex_c6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCoordinatesScalarMulSubfieldValued
import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep


