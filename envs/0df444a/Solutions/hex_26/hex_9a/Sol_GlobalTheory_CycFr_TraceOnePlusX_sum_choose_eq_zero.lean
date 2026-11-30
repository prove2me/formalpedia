-- Prove2me | solution 1 for GlobalTheory.CycFr.TraceOnePlusX.sum_choose_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:45:53.725985+00:00
-- url     : https://prove2.me/submissions/6fe9976c-fba4-4923-830c-27b488ed08f1

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
import Theorems.hex_e3.hex_9e.Thm_GlobalTheory_CycFr_TraceOnePlusX_factorial_mul_sum_choose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.CycFr
open GlobalTheory GlobalTheory.CycFr GlobalTheory.CycFr.TraceOnePlusX
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CycFr.TraceOnePlusX
theorem _root_.solution (D : Finset ℤ_[l]ˣ) (hl : l ≠ 2) (hc : D.card = l - 1)
    (hD : ∀ δ ∈ D, IsOfFinOrder δ) (k : ℕ) (hk : k ≠ 0) (hk2 : k < l - 1) :
    ∑ δ ∈ D, Ring.choose (δ : ℤ_[l]) k = 0 := by
  have h := factorial_mul_sum_choose D hl hc hD k hk (by omega)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [descPochhammer_natDegree]), mul_zero] at h
  exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast k.factorial_ne_zero)
end GlobalTheory.CycFr.TraceOnePlusX
