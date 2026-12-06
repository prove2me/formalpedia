-- Prove2me | Definitions.hex_73.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleCurvatureFormulaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleCurvatureFormulaStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:58:18.242661+00:00
-- url     : https://prove2.me/theorems/73a1db6c-14aa-5862-8038-e326d959dec7
-- title:
--   Quotient Bundle Curvature Formula Statement
-- statement:
--   Definitions and structural lemmas for Quotient Bundle Curvature Formula Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientBundleCurvatureFormulaStatement.lean

import Mathlib
import Definitions.hex_50.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleCurvatureFormula
import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms


