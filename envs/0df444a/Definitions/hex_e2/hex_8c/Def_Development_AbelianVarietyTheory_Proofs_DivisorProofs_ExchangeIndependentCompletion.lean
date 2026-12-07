-- Prove2me | Definitions.hex_e2.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExchangeIndependentCompletion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExchangeIndependentCompletion
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T18:52:35.417861+00:00
-- url     : https://prove2.me/theorems/e28ceee5-9a71-50cf-a409-e7d502627931
-- title:
--   Exchange Independent Completion
-- statement:
--   Definitions and structural lemmas for Exchange Independent Completion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExchangeIndependentCompletion.lean

import Mathlib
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
namespace GlobalTheory
end GlobalTheory


