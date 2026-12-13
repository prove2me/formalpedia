-- Prove2me | solution 1 for ElliottHalberstam.twist_mul
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:11:15.363125+00:00
-- url     : https://prove2.me/submissions/ba49dbb3-ce3d-4f95-97b9-4efa126badab

import Mathlib
import Definitions.hex_7e.hex_84.Def_EH_TypeI

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
variable {q : ℕ}
theorem solution (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ) :
    twist χ (f * g) = twist χ f * twist χ g := by
  ext n
  simp only [twist_apply, mul_apply, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun x hx ↦ ?_
  have hn : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.1 hx).1
  rw [← hn]
  push_cast
  rw [map_mul]
  ring
