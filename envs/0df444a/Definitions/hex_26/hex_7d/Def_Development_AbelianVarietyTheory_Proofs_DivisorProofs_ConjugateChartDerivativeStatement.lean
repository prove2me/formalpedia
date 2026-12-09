-- Prove2me | Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateChartDerivativeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateChartDerivativeStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-09T00:18:24.129844+00:00
-- url     : https://prove2.me/theorems/267d3ff9-c164-52b0-836f-b1e749f98e66
-- title:
--   Conjugate Chart Derivative Statement
-- statement:
--   Definitions and structural lemmas for Conjugate Chart Derivative Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateChartDerivativeStatement.lean

import Mathlib
import Definitions.hex_0c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateChartDerivative
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexConjugate


