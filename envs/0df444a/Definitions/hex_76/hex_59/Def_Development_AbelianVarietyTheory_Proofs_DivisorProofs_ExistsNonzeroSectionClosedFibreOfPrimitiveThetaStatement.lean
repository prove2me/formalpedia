-- Prove2me | Definitions.hex_76.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroSectionClosedFibreOfPrimitiveThetaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroSectionClosedFibreOfPrimitiveThetaStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:31:37.161039+00:00
-- url     : https://prove2.me/theorems/76595ad1-632b-5d85-91f0-8793377cd4ce
-- title:
--   Exists Nonzero Section Closed Fibre Of Primitive Theta Statement
-- statement:
--   Definitions and structural lemmas for Exists Nonzero Section Closed Fibre Of Primitive Theta Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNonzeroSectionClosedFibreOfPrimitiveThetaStatement.lean

import Mathlib
import Definitions.hex_15.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroSectionClosedFibreOfPrimitiveTheta
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


