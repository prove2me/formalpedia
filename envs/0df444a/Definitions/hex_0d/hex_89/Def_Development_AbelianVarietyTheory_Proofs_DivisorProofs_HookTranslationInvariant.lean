-- Prove2me | Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariant
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:12:51.693726+00:00
-- url     : https://prove2.me/theorems/0d89a7ba-89ec-599e-87bd-1485d0daa9bf
-- title:
--   Hook Translation Invariant
-- statement:
--   Definitions and structural lemmas for Hook Translation Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookTranslationInvariant.lean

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
namespace GlobalTheory.FlagHookShift
def shiftE {N : ℕ} (n : Fin N → ℕ) : Polynomial (MvPolynomial (Fin N) ℝ) :=
  Matrix.det (Matrix.of fun i c : Fin N =>
    Polynomial.C (C (((n c).factorial : ℝ)⁻¹)) * (Polynomial.X + Polynomial.C (X i)) ^ n c)
end GlobalTheory.FlagHookShift


