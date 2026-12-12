-- Prove2me | Definitions.hex_cb.hex_2f.Def_Def_QStab_Cert_Bernstein
-- name    : Def_QStab_Cert_Bernstein
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-12T01:13:38.682104+00:00
-- url     : https://prove2.me/theorems/cb2fac11-fa99-536e-92ee-514ec8e47860

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Mathlib

/-!
# Bernstein bounds for cubics (toolkit)

For a real cubic `F(x) = k₀ + k₁x + k₂x² + k₃x³` on a unit interval `[j, j+1]`, the Bernstein coefficients are
`F(j)`, `F(j) + F'(j)/3`, `F(j+1) - F'(j+1)/3`, `F(j+1)`; since the Bernstein basis is nonnegative and sums to
`1`, `F` is bounded above on `[j, j+1]` by their maximum. We state it scaled by `3` (integral coefficients).
-/

set_option autoImplicit false

namespace QStab.Cert

/-- The cubic `k₀ + k₁x + k₂x² + k₃x³`. -/
def cubic (k0 k1 k2 k3 x : ℝ) : ℝ := k0 + k1 * x + k2 * x ^ 2 + k3 * x ^ 3

/-- Its derivative `k₁ + 2k₂x + 3k₃x²`. -/
def cubicDeriv (k1 k2 k3 x : ℝ) : ℝ := k1 + 2 * k2 * x + 3 * k3 * x ^ 2

/-- The Bernstein form of a cubic on `[j, j+1]` (scaled by `3`). -/
lemma cubic_bernstein_eq (k0 k1 k2 k3 j s : ℝ) :
    3 * cubic k0 k1 k2 k3 (j + s) =
      (1 - s) ^ 3 * (3 * cubic k0 k1 k2 k3 j) +
      3 * s * (1 - s) ^ 2 * (3 * cubic k0 k1 k2 k3 j + cubicDeriv k1 k2 k3 j) +
      3 * s ^ 2 * (1 - s) * (3 * cubic k0 k1 k2 k3 (j + 1) - cubicDeriv k1 k2 k3 (j + 1)) +
      s ^ 3 * (3 * cubic k0 k1 k2 k3 (j + 1)) := by
  unfold cubic cubicDeriv; ring

/-- **Bernstein bound** on `[j, j+1]`: if the four scaled Bernstein coefficients are `≤ T`, then so is
`3 F(j + s)` for `s ∈ [0, 1]`. -/
lemma cubic_bernstein_le (k0 k1 k2 k3 j s T : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h0 : 3 * cubic k0 k1 k2 k3 j ≤ T)
    (h1 : 3 * cubic k0 k1 k2 k3 j + cubicDeriv k1 k2 k3 j ≤ T)
    (h2 : 3 * cubic k0 k1 k2 k3 (j + 1) - cubicDeriv k1 k2 k3 (j + 1) ≤ T)
    (h3 : 3 * cubic k0 k1 k2 k3 (j + 1) ≤ T) :
    3 * cubic k0 k1 k2 k3 (j + s) ≤ T := by
  rw [cubic_bernstein_eq]
  have ht : 0 ≤ 1 - s := by linarith
  have w0 : 0 ≤ (1 - s) ^ 3 := pow_nonneg ht 3
  have w1 : 0 ≤ 3 * s * (1 - s) ^ 2 := by positivity
  have w2 : 0 ≤ 3 * s ^ 2 * (1 - s) := by positivity
  have w3 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
  have hsum : (1 - s) ^ 3 + 3 * s * (1 - s) ^ 2 + 3 * s ^ 2 * (1 - s) + s ^ 3 = 1 := by ring
  calc _ ≤ (1 - s) ^ 3 * T + 3 * s * (1 - s) ^ 2 * T + 3 * s ^ 2 * (1 - s) * T + s ^ 3 * T := by
        gcongr
    _ = T := by rw [← add_mul, ← add_mul, ← add_mul, hsum, one_mul]

end QStab.Cert


