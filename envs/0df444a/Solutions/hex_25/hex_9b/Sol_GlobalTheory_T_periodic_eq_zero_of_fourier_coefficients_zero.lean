-- Prove2me | solution 1 for GlobalTheory.T.periodic_eq_zero_of_fourier_coefficients_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:42:24.65929+00:00
-- url     : https://prove2.me/submissions/e1140dc6-c076-4009-8c41-dba23bfc2afe

import Mathlib
import Definitions.hex_68.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodicEqZeroOfFourierCoefficientsZero
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_0c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodicEqZeroOfFourierCoefficientsZeroStatement
import Theorems.hex_70.hex_dd.Thm_GlobalTheory_CuspGeneric_eq_zero_of_avg_character_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (ι : Type) [Fintype ι] (ψ : AddChar (Ad E) ℂ), StdPsi ψ → ∀ Φ : (ι → Ad E) → ℂ, Per (ratV E ι) Φ → (∀ ξ : ι → E, avg (ratV E ι) (fun x => ψ (-dot ξ x) * Φ x) = 0) → Φ = 0 := by
  first | exact @GlobalTheory.CuspGeneric.eq_zero_of_avg_character_eq_zero | exact GlobalTheory.CuspGeneric.eq_zero_of_avg_character_eq_zero | (intros; apply GlobalTheory.CuspGeneric.eq_zero_of_avg_character_eq_zero <;> assumption)
end _root_.GlobalTheory.T
