-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag.elem_conj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:32:11.766802+00:00
-- url     : https://prove2.me/submissions/5267748d-d23c-4b6f-8c7f-6a3bafc6d09e

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_38.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinors
import Theorems.hex_c4.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_mul_elem_apply
import Theorems.hex_c4.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_PB_GramSchmidtFlag_elem_conj_mul_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open Matrix
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
theorem _root_.solution (A : Matrix (Fin N) (Fin N) ℂ) (k : Fin N) (w : Fin N → ℂ) (i m : Fin N) :
    ((elem k w)ᴴ * A * elem k w) i m =
      A i m + A i k * w m + star (w i) * A k m + star (w i) * A k k * w m := by
  rw [mul_elem_apply, elem_conj_mul_apply, elem_conj_mul_apply]
  ring
end GlobalTheory.CompanionTheory.Ar.PB.GramSchmidtFlag
