-- Prove2me | Definitions.hex_99.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivLetterPushforwardEqColumnActionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivLetterPushforwardEqColumnActionStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:48:28.359213+00:00
-- url     : https://prove2.me/theorems/99d94cde-62af-5464-916d-1b4e54f4c6d2
-- title:
--   Poly Deriv Letter Pushforward Eq Column Action Statement
-- statement:
--   Definitions and structural lemmas for Poly Deriv Letter Pushforward Eq Column Action Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/PolyDerivLetterPushforwardEqColumnActionStatement.lean

import Mathlib
import Definitions.hex_f3.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivLetterPushforwardEqColumnAction
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict GlobalTheory.Phase GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence


