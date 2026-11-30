-- Prove2me | solution 1 for Formalism.L2.AlgTh.power_log_derivative_jets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:03:31.920015+00:00
-- url     : https://prove2.me/submissions/38639604-849d-48e0-a5c9-1545c5c6ca8e

import Definitions.hex_96.hex_a6.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementA
import Definitions.hex_50.hex_c1.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_LogDerivativeJetsIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
namespace Formalism.L2.AlgTh
theorem _root_.solution : PowLogDer := by
  intro K _ _ G V c M hM hc h
  cases M with
  | zero => omega
  | succ n =>
    have hd := congrArg (PowerSeries.derivative K) h
    rw [Derivation.leibniz_pow, Derivation.leibniz, PowerSeries.derivative_C] at hd
    simp only [smul_eq_mul, nsmul_eq_mul, smul_zero, add_zero, add_tsub_cancel_right] at hd
    have hC : (PowerSeries.C (c ^ (n + 1)) : PowerSeries K) ≠ 0 := by
      intro h0
      apply pow_ne_zero (n + 1) hc
      simpa using congrArg PowerSeries.constantCoeff h0
    apply mul_left_cancel₀ hC
    rw [map_natCast]
    linear_combination (-((n + 1 : ℕ) : PowerSeries K) * PowerSeries.derivative K G) * h + G * hd
end Formalism.L2.AlgTh
