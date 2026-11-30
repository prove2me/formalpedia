-- Prove2me | solution 1 for GlobalTheory.HookKill.altCoeff_update_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:08:05.171054+00:00
-- url     : https://prove2.me/submissions/7fc4bcb6-3bb9-4811-92f4-b0f36ff4a084

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_9e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOther
import Theorems.hex_2f.hex_cf.Thm_GlobalTheory_HookKill_altCoeff_perm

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
open GlobalTheory GlobalTheory.HookKill
namespace GlobalTheory.HookKill
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (n : ι → Fin N → ℕ)
    (τ : ι) (P : MvPolynomial (ι × Fin N) ℝ) (m : Fin N → ℕ) (π : Equiv.Perm (Fin N)) :
    altCoeff (Function.update n τ (m ∘ π)) P
      = ((Equiv.Perm.sign π : ℤ) : ℝ) * altCoeff (Function.update n τ m) P := by
  have h := altCoeff_perm (Function.update n τ m) (Pi.mulSingle τ π) P
  have h1 : (fun t => Function.update n τ m t ∘ (Pi.mulSingle τ π : ι → Equiv.Perm (Fin N)) t)
      = Function.update n τ (m ∘ π) := by
    funext t
    by_cases ht : t = τ
    · subst ht; simp
    · simp [ht]
  have h2 : (∏ t, ((Equiv.Perm.sign ((Pi.mulSingle τ π : ι → Equiv.Perm (Fin N)) t) : ℤ) : ℝ))
      = ((Equiv.Perm.sign π : ℤ) : ℝ) := by
    rw [Finset.prod_eq_single τ]
    · simp
    · intro t _ ht; simp [ht]
    · simp
  rw [h1, h2] at h
  exact h
end GlobalTheory.HookKill
