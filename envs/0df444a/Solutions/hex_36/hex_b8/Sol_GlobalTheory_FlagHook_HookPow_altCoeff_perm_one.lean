-- Prove2me | solution 1 for GlobalTheory.FlagHook.HookPow.altCoeff_perm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:51:13.047643+00:00
-- url     : https://prove2.me/submissions/f4b8c6ec-2d88-4f34-a4f1-e0266d3a22f8

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_9b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSum
import Theorems.hex_ce.hex_98.Thm_GlobalTheory_FlagHook_HookPow_altCoeff_perm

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
open GlobalTheory GlobalTheory.FlagHook GlobalTheory.FlagHook.HookPow
namespace GlobalTheory.FlagHook.HookPow
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (n : ι → Fin N → ℕ)
    (τ : ι) (π : Equiv.Perm (Fin N)) (P : MvPolynomial (ι × Fin N) ℝ) :
    altCoeff (Function.update n τ (fun c => n τ (π c))) P =
      ((Equiv.Perm.sign π : ℤ) : ℝ) * altCoeff n P := by
  have h := altCoeff_perm n (Function.update 1 τ π) P
  rw [Finset.prod_eq_single τ (by intro b _ hb; simp [Function.update_of_ne hb]) (by simp)] at h
  simp only [Function.update_self] at h
  rw [← h]
  congr 1
  funext t c
  by_cases ht : t = τ
  · subst ht; simp
  · simp [Function.update_of_ne ht]
end GlobalTheory.FlagHook.HookPow
