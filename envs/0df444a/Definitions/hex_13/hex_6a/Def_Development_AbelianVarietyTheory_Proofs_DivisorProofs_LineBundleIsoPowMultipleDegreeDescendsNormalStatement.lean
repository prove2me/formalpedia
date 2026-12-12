-- Prove2me | Definitions.hex_13.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoPowMultipleDegreeDescendsNormalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoPowMultipleDegreeDescendsNormalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:50:28.301984+00:00
-- url     : https://prove2.me/theorems/136a2a03-d031-5f7d-97e4-bade230a6a1f
-- title:
--   Line Bundle Iso Pow Multiple Degree Descends Normal Statement
-- statement:
--   Definitions and structural lemmas for Line Bundle Iso Pow Multiple Degree Descends Normal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleIsoPowMultipleDegreeDescendsNormalStatement.lean

import Mathlib
import Definitions.hex_1e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoPowMultipleDegreeDescendsNormal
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


