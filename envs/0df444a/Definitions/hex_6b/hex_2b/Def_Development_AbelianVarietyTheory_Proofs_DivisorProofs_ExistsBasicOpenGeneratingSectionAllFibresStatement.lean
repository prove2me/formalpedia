-- Prove2me | Definitions.hex_6b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenGeneratingSectionAllFibresStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenGeneratingSectionAllFibresStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:47:12.008928+00:00
-- url     : https://prove2.me/theorems/6b2b6e6a-8105-576d-9de1-f8704b43a300
-- title:
--   Exists Basic Open Generating Section All Fibres Statement
-- statement:
--   Definitions and structural lemmas for Exists Basic Open Generating Section All Fibres Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasicOpenGeneratingSectionAllFibresStatement.lean

import Mathlib
import Definitions.hex_f2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenGeneratingSectionAllFibres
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


