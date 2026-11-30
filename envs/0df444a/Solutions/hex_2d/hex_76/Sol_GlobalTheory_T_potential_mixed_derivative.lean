-- Prove2me | solution 1 for GlobalTheory.T.potential_mixed_derivative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:41:12.212332+00:00
-- url     : https://prove2.me/submissions/f9417b8f-5d15-41dd-bd04-afaddef9685e

import Mathlib
import Definitions.hex_cd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialMixedDerivative
import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_d4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialMixedDerivativeStatement
import Theorems.hex_bd.hex_df.Thm_GlobalTheory_TorsionForm_FlatAcyc_dd_real_hessian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} (ψ : (Fin g → ℂ) → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (Ω : (Fin g → ℂ) → (Fin g → ℂ) → ℝ) (z : Fin g → ℂ)
    (hΩ : ∀ v w, fderiv ℝ (fun z' => fderiv ℝ ψ z' (Complex.I • w)) z v -
      fderiv ℝ (fun z' => fderiv ℝ ψ z' (Complex.I • v)) z w = 4 * π * Ω v w)
    (a c : Fin g),
    d10 (fun z' => d01 (fun z'' => (ψ z'' : ℂ)) z' (ev c)) z (ev a) =
      -(π : ℂ) * Ω (ev a) (Complex.I • ev c) + (π : ℂ) * Complex.I * Ω (ev a) (ev c) := by
  first | exact @GlobalTheory.TorsionForm.FlatAcyc.dd_real_hessian | exact GlobalTheory.TorsionForm.FlatAcyc.dd_real_hessian | (intros; apply GlobalTheory.TorsionForm.FlatAcyc.dd_real_hessian <;> assumption)
end _root_.GlobalTheory.T
