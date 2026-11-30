-- Prove2me | solution 1 for GlobalTheory.CokerL.inv_mul_coeff_eq_of_X_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:44:34.503035+00:00
-- url     : https://prove2.me/submissions/d2cde9e7-aebd-4e20-9576-bb4ed6c3b26e

import Mathlib
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_25.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPrimePowLatticeOfXPowSmulMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.CokerL
open Matrix
namespace GlobalTheory.CokerL
theorem _root_.solution {K : Type} [Field K] {N : ℕ} {c : K} (hc : c ≠ 0)
    {f g : K⟦X⟧} (h : X ^ N * f = c • g) (k : ℕ) : c⁻¹ * coeff k f = coeff (k + N) g := by
  have := congrArg (coeff (k + N)) h
  rw [coeff_X_pow_mul, coeff_smul, smul_eq_mul] at this
  rw [this, inv_mul_cancel_left₀ hc]
end GlobalTheory.CokerL
