-- Prove2me | solution 1 for ElliottHalberstam.vaughan_identity
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:11:15.413032+00:00
-- url     : https://prove2.me/submissions/8303e858-9d17-438a-90fa-1a1411a9f8d9

import Mathlib
import Definitions.hex_d7.hex_33.Def_EH_Vaughan

section
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

theorem low_add_high (f : ArithmeticFunction ℝ) (U : ℕ) : low f U + high f U = f := by
  ext n
  by_cases h : n ≤ U <;> simp [h]

end ElliottHalberstam
end

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
theorem solution (U V : ℕ) :
    (Λ : ArithmeticFunction ℝ) =
      low Λ V + low (μ : ArithmeticFunction ℝ) U * log
        - low (μ : ArithmeticFunction ℝ) U * low Λ V * (ζ : ArithmeticFunction ℝ)
        + high (μ : ArithmeticFunction ℝ) U * high Λ V * (ζ : ArithmeticFunction ℝ) := by
  have h1 := (low_add_high Λ V).symm
  have h2 := (low_add_high (μ : ArithmeticFunction ℝ) U).symm
  have h3 : (Λ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = log := vonMangoldt_mul_zeta
  have h4 : (μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ) = 1 :=
    coe_moebius_mul_coe_zeta
  linear_combination h1 + low (μ : ArithmeticFunction ℝ) U * h3
    - low (μ : ArithmeticFunction ℝ) U * (ζ : ArithmeticFunction ℝ) * h1
    + high Λ V * (ζ : ArithmeticFunction ℝ) * h2 - high Λ V * h4
