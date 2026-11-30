-- Prove2me | Definitions.hex_9e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOther
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOther
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:11:43.981903+00:00
-- url     : https://prove2.me/theorems/9e8cb203-5bcb-4edc-a249-454e2921681e
-- title:
--   Hook Functional Power Sum Other
-- statement:
--   Definitions and structural lemmas for Hook Functional Power Sum Other, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookFunctionalPowerSumOther.lean

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
namespace GlobalTheory.HookKill
section Alt
variable {N : ℕ} (B : (Fin N → ℕ) → ℝ)
  (hB : ∀ (m : Fin N → ℕ) (π : Equiv.Perm (Fin N)), B (m ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * B m)
include hB
end Alt
end GlobalTheory.HookKill


