-- Prove2me | Definitions.hex_37.hex_49.Def_BridgeV2_Bound
-- name    : BridgeV2_Bound
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-03T13:04:59.295897+00:00
-- url     : https://prove2.me/theorems/37494e93-7db5-5980-9b5a-9c9c55952935
-- title:
--   Vanishing exponent to a fixed exponent with linear overhead
-- statement:
--   If $W(n)\le n(1+\log n)^{1/2+\delta_n}$ eventually with $\delta_n\to0$, then for every $j\ge1$, eventually $W(n)+(S+6)n+11\le(S+18)n(1+\log n)^{1/2+1/(j+2)}$.
--
--   This converts the vanishing-exponent worst case of the source machine into the fixed-exponent sequence required by the uniform multiplier theorem, with an explicit constant.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes, November 24 2026, preprint, p. 5, Theorem 5.1; Lean formalization in ComparatorChallenges/NearSquareRootMultiplication.lean.

import Mathlib

namespace OAI.Computability.NearSquareRoot

open Filter
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 0

/-- Transport an eventual worst-case bound with a vanishing excess exponent
`W n ≤ n * (1 + log n)^(1/2 + δ n)` into a fixed-exponent bound with a linear
overhead. The constant is explicit: `C = S + 18`.

The argument uses only that `δ → 0`, so eventually `δ n ≤ 1/(j+2)` (positive
because `j ≥ 1`), that `1 ≤ 1 + log n` for `n ≥ 1`, monotonicity of `rpow` in
the exponent for bases `≥ 1`, and that `10 ≤ 10*n` for `n ≥ 1`. -/
lemma eventual_linear_overhead_bound
    (W : ℕ → ℕ) (S : ℕ) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hW : ∀ᶠ n : ℕ in atTop,
      (W n : ℝ) ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + δ n))
    (j : ℕ) (hj : 1 ≤ j) :
    ∀ᶠ n : ℕ in atTop,
      (W n : ℝ) + ((S : ℝ) + 6) * (n : ℝ) + 11 ≤
        ((S : ℝ) + 18) * (n : ℝ) *
          (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (j + 2 : ℝ)) := by
  have hj2pos : (0 : ℝ) < (j + 2 : ℝ) := by positivity
  have hinvpos : (0 : ℝ) < 1 / (j + 2 : ℝ) := one_div_pos.mpr hj2pos
  have hδle : ∀ᶠ n : ℕ in atTop, δ n ≤ 1 / (j + 2 : ℝ) :=
    Filter.Tendsto.eventually_le_const hinvpos hδ
  have hn1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n :=
    Filter.eventually_atTop.2 ⟨1, fun b hb => hb⟩
  filter_upwards [hW, hδle, hn1] with n hWn hδn hnge1
  have hnge1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnge1
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hbase : (1 : ℝ) ≤ 1 + Real.log (n : ℝ) := by
    have hlog : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    linarith
  have hexp_le : (1 / 2 : ℝ) + δ n ≤ (1 / 2 : ℝ) + 1 / (j + 2 : ℝ) := by
    linarith
  set B : ℝ := (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (j + 2 : ℝ)) with hB
  have hrpow : (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + δ n) ≤ B := by
    rw [hB]
    exact Real.rpow_le_rpow_of_exponent_le hbase hexp_le
  have hW_le : (W n : ℝ) ≤ (n : ℝ) * B := by
    calc
      (W n : ℝ) ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + δ n) := hWn
      _ ≤ (n : ℝ) * B := mul_le_mul_of_nonneg_left hrpow (le_of_lt hnpos)
  have hlin : ((S : ℝ) + 6) * (n : ℝ) + 11 ≤ ((S : ℝ) + 17) * (n : ℝ) := by
    nlinarith
  have hexp_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) + 1 / (j + 2 : ℝ) := by positivity
  have hBge1 : (1 : ℝ) ≤ B := by
    rw [hB]
    exact Real.one_le_rpow hbase hexp_nonneg
  have hSn17_nonneg : (0 : ℝ) ≤ ((S : ℝ) + 17) * (n : ℝ) := by positivity
  have hlinB : ((S : ℝ) + 17) * (n : ℝ) ≤ ((S : ℝ) + 17) * (n : ℝ) * B := by
    simpa [mul_assoc] using (mul_le_mul_of_nonneg_left hBge1 hSn17_nonneg)
  calc
    (W n : ℝ) + ((S : ℝ) + 6) * (n : ℝ) + 11
        = (W n : ℝ) + (((S : ℝ) + 6) * (n : ℝ) + 11) := by ring
    _ ≤ (n : ℝ) * B + ((S : ℝ) + 17) * (n : ℝ) := by linarith
    _ ≤ (n : ℝ) * B + ((S : ℝ) + 17) * (n : ℝ) * B := by linarith
    _ = ((S : ℝ) + 18) * (n : ℝ) * B := by ring

end OAI.Computability.NearSquareRoot


