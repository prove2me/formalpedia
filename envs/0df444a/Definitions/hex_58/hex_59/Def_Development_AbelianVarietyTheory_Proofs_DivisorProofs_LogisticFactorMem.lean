-- Prove2me | Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:32:02.398215+00:00
-- url     : https://prove2.me/theorems/5859c7bc-e0ba-4820-abc3-88d055f0584d
-- title:
--   Logistic Factor Mem
-- statement:
--   Definitions and structural lemmas for Logistic Factor Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogisticFactorMem.lean

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.InterpCurv
def logisticFactor (κ L u : ℝ) : ℝ := 1 / (1 + Real.exp (κ * (u - L)))
def weightProfile (χ : ℝ → ℝ) (κ L t u : ℝ) : ℝ :=
  t * (χ (u / L) / (1 + Real.exp (κ * (u - L))))
end GlobalTheory.InterpCurv


