-- Prove2me | Definitions.hex_02.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiformHeightLowerBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiformHeightLowerBoundStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T18:59:19.72548+00:00
-- url     : https://prove2.me/theorems/0284c08e-4de4-5cc6-9f0a-157e1f6dc624
-- title:
--   Multiform Height Lower Bound Statement
-- statement:
--   Definitions and structural lemmas for Multiform Height Lower Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiformHeightLowerBoundStatement.lean

import Mathlib
import Definitions.hex_94.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiformHeightLowerBound
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort


