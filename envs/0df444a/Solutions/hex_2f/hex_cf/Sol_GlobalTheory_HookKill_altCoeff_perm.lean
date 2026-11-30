-- Prove2me | solution 1 for GlobalTheory.HookKill.altCoeff_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:58:28.961609+00:00
-- url     : https://prove2.me/submissions/a6e04d68-3e3c-405e-80ad-5e92b9812933

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_9e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOther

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
    (π : ι → Equiv.Perm (Fin N)) (P : MvPolynomial (ι × Fin N) ℝ) :
    altCoeff (fun t => n t ∘ π t) P
      = (∏ t, ((Equiv.Perm.sign (π t) : ℤ) : ℝ)) * altCoeff n P := by
  unfold altCoeff
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft π)⁻¹]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    simp
  · congr 2
    funext x
    simp
end GlobalTheory.HookKill
