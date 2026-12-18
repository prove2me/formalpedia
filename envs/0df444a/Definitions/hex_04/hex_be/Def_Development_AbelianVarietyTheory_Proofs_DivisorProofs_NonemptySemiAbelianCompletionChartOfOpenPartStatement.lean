-- Prove2me | Definitions.hex_04.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptySemiAbelianCompletionChartOfOpenPartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptySemiAbelianCompletionChartOfOpenPartStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T00:25:24.739162+00:00
-- url     : https://prove2.me/theorems/04be6bde-854f-59a9-99d7-49d0f0d5e320
-- title:
--   Nonempty Semi Abelian Completion Chart Of Open Part Statement
-- statement:
--   Definitions and structural lemmas for Nonempty Semi Abelian Completion Chart Of Open Part Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptySemiAbelianCompletionChartOfOpenPartStatement.lean

import Mathlib
import Definitions.hex_24.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptySemiAbelianCompletionChartOfOpenPart
import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


