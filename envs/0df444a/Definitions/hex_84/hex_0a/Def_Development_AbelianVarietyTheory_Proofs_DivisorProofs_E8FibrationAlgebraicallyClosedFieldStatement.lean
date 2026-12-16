-- Prove2me | Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8FibrationAlgebraicallyClosedFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8FibrationAlgebraicallyClosedFieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:00:42.964018+00:00
-- url     : https://prove2.me/theorems/840a100a-54eb-5a6e-b563-afd7f309b807
-- title:
--   E8 Fibration Algebraically Closed Field Statement
-- statement:
--   Definitions and structural lemmas for E8 Fibration Algebraically Closed Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/E8FibrationAlgebraicallyClosedFieldStatement.lean

import Mathlib
import Definitions.hex_10.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8FibrationAlgebraicallyClosedField
import Mathlib
import Definitions.hex_aa.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsE8WeightedBundle
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_GoodClass
import Definitions.hex_64.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsArBaseAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory


