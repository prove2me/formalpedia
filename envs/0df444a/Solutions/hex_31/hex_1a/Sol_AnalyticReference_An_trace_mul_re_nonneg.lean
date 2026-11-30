-- Prove2me | solution 1 for AnalyticReference.An.trace_mul_re_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:42:02.593622+00:00
-- url     : https://prove2.me/submissions/88e7ff7b-2aaf-407a-93b0-76f82bdaecc3

import Mathlib
import Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg
import Theorems.hex_68.hex_10.Thm_AnalyticReference_An_exists_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open Matrix
open scoped ComplexOrder MatrixOrder
variable {r k : ℕ}
namespace AnalyticReference.An
theorem _root_.solution {X Y : Matrix (Fin r) (Fin r) ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  obtain ⟨S, hS⟩ := exists_factor hX
  have h1 := (hY.mul_mul_conjTranspose_same S).trace_nonneg
  have h2 : (S * Y * Sᴴ).trace = (X * Y).trace := by rw [hS, trace_mul_cycle]
  rw [h2] at h1
  exact (Complex.nonneg_iff.1 h1).1
end AnalyticReference.An
