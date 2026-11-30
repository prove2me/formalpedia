-- Prove2me | Definitions.hex_a3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnSummableFourierSeriesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnSummableFourierSeriesStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:52:14.742842+00:00
-- url     : https://prove2.me/theorems/a3d30a48-b851-45ed-8c07-5d770391bf21
-- title:
--   Differentiable On Summable Fourier Series Statement
-- statement:
--   Definitions and structural lemmas for Differentiable On Summable Fourier Series Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnSummableFourierSeriesStatement.lean

import Mathlib
import Definitions.hex_c8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnSummableFourierSeries
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TauPeriod Complex
open scoped Real ContDiff


