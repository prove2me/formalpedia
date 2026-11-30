-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.AltPf.cpow_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:55:17.041161+00:00
-- url     : https://prove2.me/submissions/e48045df-9dc9-41f1-89a2-9c1e871fb90f

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.Jp.AltPf
theorem _root_.solution {q : ℕ} (hq : 0 < q) (H : ℝ≥0) (a b : ℕ) (u : ℂ)
    (e : H * (q : ℝ≥0) ^ (2 * b) = (q : ℝ≥0) ^ (2 * a)) :
    ((H : ℝ) : ℂ) ^ u = (q : ℂ) ^ (((a : ℂ) - b) * (2 * u)) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have e' : (H : ℝ) * (q : ℝ) ^ (2 * b) = (q : ℝ) ^ (2 * a) := by exact_mod_cast e
  have hH : (H : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at e'
    exact (pow_pos hqr _).ne e'
  have hlog : Real.log H = (2 * (a : ℝ) - 2 * b) * Real.log q := by
    have := congrArg Real.log e'
    rw [Real.log_mul hH (pow_pos hqr _).ne', Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have hHc : ((H : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hH
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Complex.cpow_def_of_ne_zero hHc, Complex.cpow_def_of_ne_zero hqc]
  congr 1
  rw [← Complex.ofReal_log H.coe_nonneg, hlog, show (q : ℂ) = ((q : ℝ) : ℂ) by simp,
    ← Complex.ofReal_log hqr.le]
  push_cast
  ring
end GlobalTheory.CompanionTheory.Jp.AltPf
