-- Prove2me | solution 1 for GlobalTheory.FlagHookShift.derivative_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:46:05.381164+00:00
-- url     : https://prove2.me/submissions/137ebfea-5276-44d3-ac38-0baef6245315

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariant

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
open GlobalTheory GlobalTheory.FlagHookShift
namespace GlobalTheory.FlagHookShift
theorem _root_.solution {N : ℕ} (m : ℕ) (i : Fin N) :
    Polynomial.derivative (Polynomial.C (C (((m + 1).factorial : ℝ)⁻¹)) *
      (Polynomial.X + Polynomial.C (X i : MvPolynomial (Fin N) ℝ)) ^ (m + 1)) =
    Polynomial.C (C ((m.factorial : ℝ)⁻¹)) * (Polynomial.X + Polynomial.C (X i)) ^ m := by
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_add_C_pow, ← mul_assoc, ← map_mul]
  congr 2
  rw [← map_natCast (C : ℝ →+* MvPolynomial (Fin N) ℝ), ← map_mul]
  congr 1
  rw [Nat.factorial_succ]
  have : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h2 : ((m : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
end GlobalTheory.FlagHookShift
