-- Prove2me | Definitions.hex_85.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantUniqueFieldPointPolarisedFibreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantUniqueFieldPointPolarisedFibreStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:19:58.571694+00:00
-- url     : https://prove2.me/theorems/85cbb673-b066-58a9-9977-2cf1a2d8b124
-- title:
--   Theta Constant Unique Field Point Polarised Fibre Statement
-- statement:
--   Definitions and structural lemmas for Theta Constant Unique Field Point Polarised Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantUniqueFieldPointPolarisedFibreStatement.lean

import Mathlib
import Definitions.hex_7d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantUniqueFieldPointPolarisedFibre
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


