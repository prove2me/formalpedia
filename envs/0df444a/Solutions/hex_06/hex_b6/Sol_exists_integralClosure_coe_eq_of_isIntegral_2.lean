-- Prove2me | solution 2 for exists_integralClosure_coe_eq_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:18:21.131812+00:00
-- url     : https://prove2.me/submissions/c6156608-3b17-4ff3-b2d0-316411f6192e

import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
theorem solution {z : ℂ} (hz : IsIntegral ℤ z) : ∃ a : integralClosure ℤ ℂ, (a : ℂ) = z := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
