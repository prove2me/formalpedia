-- Prove2me | Definitions.hex_06.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaIdealLatticeEqSumLevelTranslatesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaIdealLatticeEqSumLevelTranslatesStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T06:42:43.697217+00:00
-- url     : https://prove2.me/theorems/0684b762-0ced-5c2f-a92b-88359243f657
-- title:
--   Theta Ideal Lattice Eq Sum Level Translates Statement
-- statement:
--   Definitions and structural lemmas for Theta Ideal Lattice Eq Sum Level Translates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ThetaIdealLatticeEqSumLevelTranslatesStatement.lean

import Mathlib
import Definitions.hex_f3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaIdealLatticeEqSumLevelTranslates
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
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
open GlobalTheory.Dict


