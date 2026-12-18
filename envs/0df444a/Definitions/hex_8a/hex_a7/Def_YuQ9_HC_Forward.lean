-- Prove2me | Definitions.hex_8a.hex_a7.Def_YuQ9_HC_Forward
-- name    : YuQ9_HC_Forward
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:11:41.466804+00:00
-- url     : https://prove2.me/theorems/8aa742f5-887a-5ba7-89e5-ac73108f24c0
-- title:
--   YuQ9.HC.Forward: verbatim lift of upstream YuQ9/HC/Forward.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/HC/Forward.lean (101970 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*), Mathlib module imports are kept as they are, and the body is otherwise byte-identical to upstream: 44 public constants, 0 private. Absolute-value bars were left exactly as upstream wrote them, because no module in this card's import closure defines its own abs (the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream). Verified against the 530-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Mathlib
import Definitions.hex_21.hex_f0.Def_QStab_Fourier_Basic
import Definitions.hex_de.hex_39.Def_QStab_Fourier_HCAux
import Definitions.hex_95.hex_f4.Def_QStab_Fourier_Hypercontractive
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Forward Hypercontractivity (`p = 8` Bonami–Beckner, General `p → q` Forward HC, Rademacher Moments)

This module extends `QStab.Fourier.Hypercontractive` with:

1. **Bonami–Beckner for `p = 8`**: `E[(T_σ h)^8] ≤ (E[h^2])^4` for `σ^2 ≤ 1/7`
   (`hypercontractive_eight`), its Fourier-level version `hypercontractive_eight_level`, and
   the general semigroup form `E[(T_ρ h)^m] ≤ (E[(T_{√(m-1) ρ} h)^2])^{m/2}` for `m ∈ {4, 6, 8}`.
2. **Rademacher even moments (`j = 2..6`)**: Gaussian upper bounds up to `E[Y^{12}] ≤ 10395 v^6`,
   plus the elementary distinct-index pairing lower bound
   `E[Y^{2k}] ≥ (2k-1)!! · (v^k - C(k, 2) β^2 v^{k-1})`.
3. **Unified 2-point Log-Sobolev calculus**: proving BOTH forward 2-point hypercontractivity
   (`1 < p ≤ q`, `r^2 ≤ (p-1)/(q-1)`) and reverse 2-point hypercontractivity
   (`0 < q ≤ p < 1`, `r^2 ≤ (1-p)/(1-q)`) via Gross's 2-point LSI and log-convexity of `sinh t / t`.
4. **General forward `p → q` hypercontractivity & indicator forward HC**:
   `E[(T_r h)^q] ≤ (E[h^p])^{q/p}` for nonnegative `h` via `QStab.HC.cube_induction`, and for
   `{0, 1}`-valued indicators `h` with `E[h] = μ` and `0 ≤ r ≤ r₀ ≤ 1`,
   `E[(T_r h)^k] ≤ μ^{k / (1 + (k - 1) r₀^2)}` (for all `k ≥ 2`, in particular `k ∈ {2, 3, 4, 6, 8}`).
-/

namespace YuQ9.HC

open Finset QStab
open scoped Nat

universe u

/-! ## Part 1: Minkowski in `L⁴` and Bonami–Beckner `p = 8` -/

section BonamiEight

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Hölder's inequality `E[u³ w] ≤ P³ Q` for `u, w ≥ 0` (polynomial form via AM-GM). -/
lemma E_cube_mul_le {u w : (α → Bool) → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hw0 : ∀ x, 0 ≤ w x)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : E (fun x => u x ^ 4) ≤ P ^ 4) (hw : E (fun x => w x ^ 4) ≤ Q ^ 4) :
    E (fun x => u x ^ 3 * w x) ≤ P ^ 3 * Q := by
  rcases hP.eq_or_lt with rfl | hP'
  · have hz : ∀ x, u x = 0 := fun x => by
      have := QStab.HC.eq_zero_of_E_nonpos (f := fun x => u x ^ 4)
        (fun x => pow_nonneg (hu0 x) 4) (by simpa using hu) x
      simpa using this
    simp [hz, E_const]
  rcases hQ.eq_or_lt with rfl | hQ'
  · have hz : ∀ x, w x = 0 := fun x => by
      have := QStab.HC.eq_zero_of_E_nonpos (f := fun x => w x ^ 4)
        (fun x => pow_nonneg (hw0 x) 4) (by simpa using hw) x
      simpa using this
    simp [hz, E_const]
  -- AM-GM: `4 X³ Y ≤ 3 X⁴ + Y⁴` via `3 X⁴ + Y⁴ - 4 X³ Y = (X - Y)² (3 X² + 2 X Y + Y²) ≥ 0`
  -- with `X = Q * u x`, `Y = P * w x`.
  have key : ∀ x, 4 * P * Q ^ 3 * (u x ^ 3 * w x) ≤ 3 * Q ^ 4 * u x ^ 4 + P ^ 4 * w x ^ 4 := by
    intro x
    have hX := mul_nonneg hQ (hu0 x)
    have hY := mul_nonneg hP (hw0 x)
    have hq : 0 ≤ 3 * (Q * u x) ^ 2 + 2 * (Q * u x) * (P * w x) + (P * w x) ^ 2 := by positivity
    nlinarith [mul_nonneg (sq_nonneg (Q * u x - P * w x)) hq]
  have h1 := E_mono key
  rw [E_smul, E_add, E_smul, E_smul] at h1
  have h2 : 4 * P * Q ^ 3 * E (fun x => u x ^ 3 * w x) ≤ 4 * P * Q ^ 3 * (P ^ 3 * Q) := by
    have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 3 * Q ^ 4)
    have := mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ P ^ 4)
    nlinarith
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- Cauchy–Schwarz in `L⁴`: `E[u² w²] ≤ P² Q²` for `u, w ≥ 0`. -/
lemma E_sq_mul_sq_le {u w : (α → Bool) → ℝ}
    {P Q : ℝ} (_hP : 0 ≤ P) (_hQ : 0 ≤ Q)
    (hu : E (fun x => u x ^ 4) ≤ P ^ 4) (hw : E (fun x => w x ^ 4) ≤ Q ^ 4) :
    E (fun x => u x ^ 2 * w x ^ 2) ≤ P ^ 2 * Q ^ 2 := by
  have hcs := QStab.HC.E_mul_sq_le (fun x => u x ^ 2) (fun x => w x ^ 2)
  have hu' : E (fun x => (u x ^ 2) ^ 2) ≤ P ^ 4 := by
    convert hu using 1; congr 1; funext x; ring
  have hw' : E (fun x => (w x ^ 2) ^ 2) ≤ Q ^ 4 := by
    convert hw using 1; congr 1; funext x; ring
  have hw0 : 0 ≤ E (fun x => (w x ^ 2) ^ 2) := QStab.HC.E_nonneg_of fun x => sq_nonneg _
  have hsq : E (fun x => u x ^ 2 * w x ^ 2) ^ 2 ≤ (P ^ 2 * Q ^ 2) ^ 2 := by
    calc _ ≤ E (fun x => (u x ^ 2) ^ 2) * E (fun x => (w x ^ 2) ^ 2) := hcs
      _ ≤ P ^ 4 * Q ^ 4 := mul_le_mul hu' hw' hw0 (by positivity)
      _ = (P ^ 2 * Q ^ 2) ^ 2 := by ring
  nlinarith [mul_nonneg (sq_nonneg P) (sq_nonneg Q)]

/-- Minkowski's inequality in `L⁴` (polynomial form): `E[(u + w)⁴] ≤ (P + Q)⁴` for `u, w ≥ 0`. -/
lemma E_add_pow4_le {u w : (α → Bool) → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hw0 : ∀ x, 0 ≤ w x)
    {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hu : E (fun x => u x ^ 4) ≤ P ^ 4) (hw : E (fun x => w x ^ 4) ≤ Q ^ 4) :
    E (fun x => (u x + w x) ^ 4) ≤ (P + Q) ^ 4 := by
  have h1 : E (fun x => (u x + w x) ^ 4) =
      E (fun x => u x ^ 4) + 4 * E (fun x => u x ^ 3 * w x) +
      6 * E (fun x => u x ^ 2 * w x ^ 2) + 4 * E (fun x => w x ^ 3 * u x) +
      E (fun x => w x ^ 4) := by
    rw [show (fun x => (u x + w x) ^ 4) =
      (fun x => u x ^ 4 + 4 * (u x ^ 3 * w x) + 6 * (u x ^ 2 * w x ^ 2) +
        4 * (w x ^ 3 * u x) + w x ^ 4) from funext fun x => by ring,
      E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul]
  have h2 := E_cube_mul_le hu0 hw0 hP hQ hu hw
  have h3 := E_sq_mul_sq_le hP hQ hu hw
  have h4 := E_cube_mul_le hw0 hu0 hQ hP hw hu
  rw [h1]
  nlinarith

lemma hc8_step {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 7)
    (ih : ∀ g : (α → Bool) → ℝ, E (fun x => T σ g x ^ 8) ≤ E (fun x => g x ^ 2) ^ 4)
    (h : (Option α → Bool) → ℝ) :
    E (fun x => T σ h x ^ 8) ≤ E (fun x => h x ^ 2) ^ 4 := by
  rw [QStab.HC.E_T_pow_option, QStab.HC.E_sq_option]
  set a : (α → Bool) → ℝ := fun y => (h (QStab.HC.ocons true y) + h (QStab.HC.ocons false y)) / 2
  set b : (α → Bool) → ℝ := fun y => (h (QStab.HC.ocons true y) - h (QStab.HC.ocons false y)) / 2
  have hs : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hA : E (fun x => (T σ a x ^ 2) ^ 4) ≤ E (fun x => a x ^ 2) ^ 4 := by
    rw [show (fun x => (T σ a x ^ 2) ^ 4) = (fun x => T σ a x ^ 8) from funext fun x => by ring]
    exact ih a
  have hB : E (fun x => (T σ b x ^ 2) ^ 4) ≤ E (fun x => b x ^ 2) ^ 4 := by
    rw [show (fun x => (T σ b x ^ 2) ^ 4) = (fun x => T σ b x ^ 8) from funext fun x => by ring]
    exact ih b
  calc _ ≤ E (fun x => (T σ a x ^ 2 + T σ b x ^ 2) ^ 4) := by
        apply E_mono
        intro x
        have hA2 := sq_nonneg (T σ a x)
        have hB2 := sq_nonneg (T σ b x)
        have hs2 : (σ ^ 2) ^ 2 ≤ 1 / 49 := by nlinarith
        have hs3 : (σ ^ 2) ^ 3 ≤ 1 / 343 := by nlinarith
        have hs4 : (σ ^ 2) ^ 4 ≤ 1 / 2401 := by nlinarith
        have hdiff : (T σ a x ^ 2 + T σ b x ^ 2) ^ 4 -
            ((T σ a x + σ * T σ b x) ^ 8 + (T σ a x - σ * T σ b x) ^ 8) / 2 =
            (4 - 28 * σ ^ 2) * (T σ a x ^ 2) ^ 3 * T σ b x ^ 2 +
            (6 - 70 * (σ ^ 2) ^ 2) * (T σ a x ^ 2) ^ 2 * (T σ b x ^ 2) ^ 2 +
            (4 - 28 * (σ ^ 2) ^ 3) * T σ a x ^ 2 * (T σ b x ^ 2) ^ 3 +
            (1 - (σ ^ 2) ^ 4) * (T σ b x ^ 2) ^ 4 := by ring
        have hnn : 0 ≤ (4 - 28 * σ ^ 2) * (T σ a x ^ 2) ^ 3 * T σ b x ^ 2 +
            (6 - 70 * (σ ^ 2) ^ 2) * (T σ a x ^ 2) ^ 2 * (T σ b x ^ 2) ^ 2 +
            (4 - 28 * (σ ^ 2) ^ 3) * T σ a x ^ 2 * (T σ b x ^ 2) ^ 3 +
            (1 - (σ ^ 2) ^ 4) * (T σ b x ^ 2) ^ 4 := by
          have c1 : 0 ≤ 4 - 28 * σ ^ 2 := by linarith
          have c2 : 0 ≤ 6 - 70 * (σ ^ 2) ^ 2 := by linarith
          have c3 : 0 ≤ 4 - 28 * (σ ^ 2) ^ 3 := by linarith
          have c4 : 0 ≤ 1 - (σ ^ 2) ^ 4 := by linarith
          positivity
        linarith
    _ ≤ _ := E_add_pow4_le (fun x => sq_nonneg _) (fun x => sq_nonneg _)
          (QStab.HC.E_nonneg_of fun x => sq_nonneg _)
          (QStab.HC.E_nonneg_of fun x => sq_nonneg _) hA hB

end BonamiEight

/-- Bonami–Beckner hypercontractivity for `p = 8`: `E[(T_σ h)^8] ≤ (E[h^2])^4` for `σ^2 ≤ 1/7`. -/
theorem hypercontractive_eight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ : σ ^ 2 ≤ 1 / 7) (h : (ι → Bool) → ℝ) :
    E (fun x => T σ h x ^ 8) ≤ E (fun x => h x ^ 2) ^ 4 := by
  revert h
  refine QStab.HC.cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ h : (α → Bool) → ℝ, E (fun x => T σ h x ^ 8) ≤ E (fun x => h x ^ 2) ^ 4) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα h
    have := hα (fun y => h (y ∘ e.symm))
    rw [show (fun x => T σ (fun y => h (y ∘ e.symm)) x ^ 8) = (fun x => T σ h (x ∘ e.symm) ^ 8)
      from funext fun x => by rw [QStab.HC.T_comp_equiv e σ h x]] at this
    rwa [QStab.HC.E_comp_equiv e (fun z => T σ h z ^ 8),
      QStab.HC.E_comp_equiv e (fun z => h z ^ 2)] at this
  · intro α _ _ _ h
    rw [QStab.HC.E_of_isEmpty _ (fun _ => true), QStab.HC.E_of_isEmpty _ (fun _ => true),
      QStab.HC.T_of_isEmpty]
    ring_nf
    exact le_refl _
  · intro α _ _ ih h
    exact hc8_step hσ ih h

section SemigroupHC

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- General semigroup Bonami–Beckner for `m = 4`:
`E[(T_ρ f)^4] ≤ (E[(T_{√3 ρ} f)^2])^2` for all `ρ : ℝ`. -/
theorem hypercontractive_four_T (ρ : ℝ) (h : (ι → Bool) → ℝ) :
    E (fun x => T ρ h x ^ 4) ≤ E (fun x => T (Real.sqrt 3 * ρ) h x ^ 2) ^ 2 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσ : (Real.sqrt 3 / 3) ^ 2 ≤ 1 / 3 := by rw [div_pow, hs3]; norm_num
  have hστ : Real.sqrt 3 / 3 * (Real.sqrt 3 * ρ) = ρ := by
    rw [show Real.sqrt 3 / 3 * (Real.sqrt 3 * ρ) = Real.sqrt 3 ^ 2 / 3 * ρ by ring, hs3]; ring
  have hT : (fun x => T ρ h x ^ 4) =
      (fun x => T (Real.sqrt 3 / 3) (T (Real.sqrt 3 * ρ) h) x ^ 4) := by
    funext x; rw [QStab.HC.T_T, hστ]
  rw [hT]
  exact hypercontractive_four hσ (T (Real.sqrt 3 * ρ) h)

/-- General semigroup Bonami–Beckner for `m = 6`:
`E[(T_ρ f)^6] ≤ (E[(T_{√5 ρ} f)^2])^3` for all `ρ : ℝ`. -/
theorem hypercontractive_six_T (ρ : ℝ) (h : (ι → Bool) → ℝ) :
    E (fun x => T ρ h x ^ 6) ≤ E (fun x => T (Real.sqrt 5 * ρ) h x ^ 2) ^ 3 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hσ : (Real.sqrt 5 / 5) ^ 2 ≤ 1 / 5 := by rw [div_pow, hs5]; norm_num
  have hστ : Real.sqrt 5 / 5 * (Real.sqrt 5 * ρ) = ρ := by
    rw [show Real.sqrt 5 / 5 * (Real.sqrt 5 * ρ) = Real.sqrt 5 ^ 2 / 5 * ρ by ring, hs5]; ring
  have hT : (fun x => T ρ h x ^ 6) =
      (fun x => T (Real.sqrt 5 / 5) (T (Real.sqrt 5 * ρ) h) x ^ 6) := by
    funext x; rw [QStab.HC.T_T, hστ]
  rw [hT]
  exact hypercontractive_six hσ (T (Real.sqrt 5 * ρ) h)

/-- General semigroup Bonami–Beckner for `m = 8`:
`E[(T_ρ f)^8] ≤ (E[(T_{√7 ρ} f)^2])^4` for all `ρ : ℝ`. -/
theorem hypercontractive_eight_T (ρ : ℝ) (h : (ι → Bool) → ℝ) :
    E (fun x => T ρ h x ^ 8) ≤ E (fun x => T (Real.sqrt 7 * ρ) h x ^ 2) ^ 4 := by
  have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hσ : (Real.sqrt 7 / 7) ^ 2 ≤ 1 / 7 := by rw [div_pow, hs7]; norm_num
  have hστ : Real.sqrt 7 / 7 * (Real.sqrt 7 * ρ) = ρ := by
    rw [show Real.sqrt 7 / 7 * (Real.sqrt 7 * ρ) = Real.sqrt 7 ^ 2 / 7 * ρ by ring, hs7]; ring
  have hT : (fun x => T ρ h x ^ 8) =
      (fun x => T (Real.sqrt 7 / 7) (T (Real.sqrt 7 * ρ) h) x ^ 8) := by
    funext x; rw [QStab.HC.T_T, hστ]
  rw [hT]
  exact hypercontractive_eight hσ (T (Real.sqrt 7 * ρ) h)

/-- Level-`d` Bonami–Beckner for `p = 8`: if `ĥ(S) = 0` for `|S| < d` and `7 ρ^2 ≤ 1`, then
`E[(T_ρ h)^8] ≤ (7 ρ^2)^{4 d} (E[h^2])^4`. -/
theorem hypercontractive_eight_level {ρ : ℝ} (hρ : 7 * ρ ^ 2 ≤ 1) (d : ℕ) (h : (ι → Bool) → ℝ)
    (hd : ∀ S : Finset ι, S.card < d → fc h S = 0) :
    E (fun x => T ρ h x ^ 8) ≤ (7 * ρ ^ 2) ^ (4 * d) * E (fun x => h x ^ 2) ^ 4 := by
  have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hτ : (Real.sqrt 7 * ρ) ^ 2 = 7 * ρ ^ 2 := by rw [mul_pow, hs7]
  have h1 := hypercontractive_eight_T ρ h
  have h2 := QStab.HC.E_T_sq_le_of_level (τ := Real.sqrt 7 * ρ) (by rw [hτ]; exact hρ) d h hd
  rw [hτ] at h2
  have h0 : 0 ≤ E (fun x => T (Real.sqrt 7 * ρ) h x ^ 2) := QStab.HC.E_nonneg_of fun x => sq_nonneg _
  calc _ ≤ E (fun x => T (Real.sqrt 7 * ρ) h x ^ 2) ^ 4 := h1
    _ ≤ ((7 * ρ ^ 2) ^ d * E (fun x => h x ^ 2)) ^ 4 := by gcongr
    _ = (7 * ρ ^ 2) ^ (4 * d) * E (fun x => h x ^ 2) ^ 4 := by
      rw [mul_pow, ← pow_mul, mul_comm d 4]

end SemigroupHC

/-! ## Part 2: Rademacher Even Moments (`j = 2..6`) and Distinct-Index Lower Bounds -/

section RadMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem E_radSum_pow_four_le (b : ι → ℝ) :
    E (fun x => radSum b x ^ 4) ≤ 3 * pow_sum b 2 ^ 2 := by
  simpa using E_radSum_pow_le b 2

theorem E_radSum_pow_six_le (b : ι → ℝ) :
    E (fun x => radSum b x ^ 6) ≤ 15 * pow_sum b 2 ^ 3 := by
  simpa using E_radSum_pow_le b 3

theorem E_radSum_pow_eight_le (b : ι → ℝ) :
    E (fun x => radSum b x ^ 8) ≤ 105 * pow_sum b 2 ^ 4 := by
  simpa using E_radSum_pow_le b 4

theorem E_radSum_pow_ten_le (b : ι → ℝ) :
    E (fun x => radSum b x ^ 10) ≤ 945 * pow_sum b 2 ^ 5 := by
  simpa using E_radSum_pow_le b 5

theorem E_radSum_pow_twelve_le (b : ι → ℝ) :
    E (fun x => radSum b x ^ 12) ≤ 10395 * pow_sum b 2 ^ 6 := by
  simpa using E_radSum_pow_le b 6

/-- `k! * e_k(b²) = ∑_{f : Fin k ↪ ι} ∏ r, b(f r)²`, the sum of products of `k` distinct squares. -/
noncomputable def distinctPowSum (b : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ f : Fin k ↪ ι, ∏ r : Fin k, b (f r) ^ 2

omit [DecidableEq ι] in
lemma distinctPowSum_zero (b : ι → ℝ) : distinctPowSum b 0 = 1 := by
  unfold distinctPowSum
  have : Unique (Fin 0 ↪ ι) := ⟨⟨⟨Fin.elim0, fun a => a.elim0⟩⟩, fun f => by ext a; exact a.elim0⟩
  simp

omit [DecidableEq ι] in
lemma distinctPowSum_nonneg (b : ι → ℝ) (k : ℕ) : 0 ≤ distinctPowSum b k :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _

lemma distinctPowSum_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (b : β → ℝ) (k : ℕ) :
    distinctPowSum (b ∘ e) k = distinctPowSum b k := by
  unfold distinctPowSum
  refine Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl (Fin k)) e) _ _ fun f => ?_
  refine Finset.prod_congr rfl fun r _ => ?_
  simp [Equiv.embeddingCongr]

omit [DecidableEq ι] in
lemma distinctPowSum_isEmpty [IsEmpty ι] (b : ι → ℝ) (k : ℕ) :
    distinctPowSum b k = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp [distinctPowSum_zero]
  · simp only [Nat.succ_ne_zero, if_false]
    unfold distinctPowSum
    have : IsEmpty (Fin (k + 1) ↪ ι) := ⟨fun f => IsEmpty.false (f 0)⟩
    simp

/-- Splitting `distinctPowSum b (k + 1)` on `Option α`: either `none` is not in the range of `f`,
or `none = f r₀` for a unique `r₀ : Fin (k + 1)`. -/
lemma distinctPowSum_option {α : Type*} [Fintype α] [DecidableEq α]
    (b : Option α → ℝ) (k : ℕ) :
    distinctPowSum b (k + 1) =
      distinctPowSum (fun i => b (some i)) (k + 1) +
      ((k + 1 : ℕ) : ℝ) * b none ^ 2 * distinctPowSum (fun i => b (some i)) k := by
  classical
  let b' : α → ℝ := fun i => b (some i)
  let S_avoid : Finset (Fin (k + 1) ↪ Option α) :=
    Finset.univ.filter fun f => ∀ r, f r ≠ none
  let S_hit : Fin (k + 1) → Finset (Fin (k + 1) ↪ Option α) :=
    fun r₀ => Finset.univ.filter fun f => f r₀ = none
  have hpart : (Finset.univ : Finset (Fin (k + 1) ↪ Option α)) =
      S_avoid ∪ Finset.univ.biUnion S_hit := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      true_and, true_iff, S_avoid, S_hit]
    by_cases h : ∃ r, f r = none
    · exact Or.inr h
    · push Not at h; exact Or.inl h
  have hdisj_ah : Disjoint S_avoid (Finset.univ.biUnion S_hit) := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    simp only [S_avoid, S_hit, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hf1 hf2
    obtain ⟨r, hr⟩ := hf2
    exact hf1 r hr
  have hdisj_hit : Set.PairwiseDisjoint (Set.univ : Set (Fin (k + 1))) S_hit := by
    intro r₁ _ r₂ _ hne
    change Disjoint (S_hit r₁) (S_hit r₂)
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    simp only [S_hit, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
    exact hne (f.injective (hf1.trans hf2.symm))
  unfold distinctPowSum
  rw [hpart, Finset.sum_union hdisj_ah, Finset.sum_biUnion (fun a _ b _ h => hdisj_hit (Set.mem_univ a) (Set.mem_univ b) h)]
  congr 1
  · -- Sum over `S_avoid` equals `distinctPowSum b' (k + 1)`
    refine Finset.sum_bij (fun (f : Fin (k + 1) ↪ Option α) (hf : f ∈ S_avoid) =>
        (⟨fun r => Option.get (f r) (Option.isSome_iff_ne_none.mpr ((Finset.mem_filter.mp hf).2 r)),
          fun r₁ r₂ h => f.injective (by
            dsimp only at h
            have h1 := Option.some_get (Option.isSome_iff_ne_none.mpr ((Finset.mem_filter.mp hf).2 r₁))
            have h2 := Option.some_get (Option.isSome_iff_ne_none.mpr ((Finset.mem_filter.mp hf).2 r₂))
            rw [← h1, ← h2, h])⟩ : Fin (k + 1) ↪ α)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ hf₁ f₂ hf₂ h
      apply Function.Embedding.ext; intro r
      have h1 := Option.some_get (Option.isSome_iff_ne_none.mpr ((Finset.mem_filter.mp hf₁).2 r))
      have h2 := Option.some_get (Option.isSome_iff_ne_none.mpr ((Finset.mem_filter.mp hf₂).2 r))
      have hr : Option.get (f₁ r) _ = Option.get (f₂ r) _ := congrFun (congrArg DFunLike.coe h) r
      rw [← h1, ← h2, hr]
    · intro g _
      refine ⟨g.trans ⟨some, Option.some_injective α⟩, ?_, ?_⟩
      · simp [S_avoid]
      · apply Function.Embedding.ext; intro r; simp
    · intro f hf
      refine Finset.prod_congr rfl fun r _ => ?_
      dsimp [b']
      congr 2
      exact (Option.some_get _).symm
  · -- Sum over `r₀` of `S_hit r₀` equals `(k + 1) * b none ^ 2 * distinctPowSum b' k`
    have hterm : ∀ r₀ : Fin (k + 1),
        ∑ f ∈ S_hit r₀, ∏ r : Fin (k + 1), b (f r) ^ 2 =
          b none ^ 2 * ∑ g : Fin k ↪ α, ∏ r : Fin k, b' (g r) ^ 2 := by
      intro r₀
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun (f : Fin (k + 1) ↪ Option α) (hf : f ∈ S_hit r₀) =>
          (⟨fun r => Option.get (f (r₀.succAbove r)) (Option.isSome_iff_ne_none.mpr (fun heq => by
              have h0 := (Finset.mem_filter.mp hf).2
              exact Fin.succAbove_ne r₀ r (f.injective (heq.trans h0.symm)))),
            fun r₁ r₂ h => by
              dsimp only at h
              have h1 := Option.some_get (Option.isSome_iff_ne_none.mpr (fun heq => by
                have h0 := (Finset.mem_filter.mp hf).2
                exact Fin.succAbove_ne r₀ r₁ (f.injective (heq.trans h0.symm))))
              have h2 := Option.some_get (Option.isSome_iff_ne_none.mpr (fun heq => by
                have h0 := (Finset.mem_filter.mp hf).2
                exact Fin.succAbove_ne r₀ r₂ (f.injective (heq.trans h0.symm))))
              exact Fin.succAbove_right_injective (f.injective (by rw [← h1, ← h2, h]))⟩ : Fin k ↪ α))
          ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro f₁ hf₁ f₂ hf₂ h
        apply Function.Embedding.ext; intro r
        by_cases hr : r = r₀
        · subst hr
          exact ((Finset.mem_filter.mp hf₁).2).trans ((Finset.mem_filter.mp hf₂).2).symm
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hr
          have h1 := Option.some_get (Option.isSome_iff_ne_none.mpr (fun heq => by
            have h0 := (Finset.mem_filter.mp hf₁).2
            exact Fin.succAbove_ne r₀ j (f₁.injective (heq.trans h0.symm))))
          have h2 := Option.some_get (Option.isSome_iff_ne_none.mpr (fun heq => by
            have h0 := (Finset.mem_filter.mp hf₂).2
            exact Fin.succAbove_ne r₀ j (f₂.injective (heq.trans h0.symm))))
          have hj : Option.get (f₁ (r₀.succAbove j)) _ = Option.get (f₂ (r₀.succAbove j)) _ :=
            congrFun (congrArg DFunLike.coe h) j
          rw [← h1, ← h2, hj]
      · intro g _
        -- Inverse map: send `r₀ ↦ none`, and `r ≠ r₀` via `Fin.exists_succAbove_eq` to `some (g j)`
        let inv : Fin (k + 1) → Option α := fun r =>
          if h : r = r₀ then none
          else some (g (Classical.choose (Fin.exists_succAbove_eq h)))
        have hinv_sa : ∀ j : Fin k, inv (r₀.succAbove j) = some (g j) := by
          intro j
          have hne : r₀.succAbove j ≠ r₀ := Fin.succAbove_ne r₀ j
          dsimp [inv]
          rw [dif_neg hne]
          congr 2
          exact Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))
        refine ⟨⟨inv, fun r₁ r₂ h => ?_⟩, ?_, ?_⟩
        · by_cases h1 : r₁ = r₀ <;> by_cases h2 : r₂ = r₀
          · exact h1.trans h2.symm
          · obtain ⟨j₂, rfl⟩ := Fin.exists_succAbove_eq h2
            rw [h1, hinv_sa] at h; simp [inv] at h
          · obtain ⟨j₁, rfl⟩ := Fin.exists_succAbove_eq h1
            rw [h2, hinv_sa] at h; simp [inv] at h
          · obtain ⟨j₁, rfl⟩ := Fin.exists_succAbove_eq h1
            obtain ⟨j₂, rfl⟩ := Fin.exists_succAbove_eq h2
            rw [hinv_sa, hinv_sa] at h
            rw [g.injective (Option.some.inj h)]
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, dif_pos rfl⟩
        · apply Function.Embedding.ext; intro j
          change Option.get (inv (r₀.succAbove j)) _ = g j
          apply Option.some.inj
          rw [Option.some_get, hinv_sa]
      · intro f hf
        rw [Fin.prod_univ_succAbove _ r₀]
        congr 1
        · rw [(Finset.mem_filter.mp hf).2]
        · refine Finset.prod_congr rfl fun j _ => ?_
          dsimp [b']
          congr 2
          exact (Option.some_get _).symm
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

lemma choose_two_mul_two (k : ℕ) : (2 * (k + 1)).choose 2 = (k + 1) * (2 * k + 1) := by
  rw [Nat.choose_two_right, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
    show 2 * (k + 1) * (2 * k + 1) = (k + 1) * (2 * k + 1) * 2 by ring,
    Nat.mul_div_cancel _ (by norm_num)]

/-- Lower bound on Rademacher even moments by distinct-index pairings:
`E[Y^{2k}] ≥ (2k - 1)!! · distinctPowSum b k`. -/
theorem E_radSum_pow_ge_distinctPowSum (b : ι → ℝ) (k : ℕ) :
    ((2 * k - 1)‼ : ℝ) * distinctPowSum b k ≤ E (fun x => radSum b x ^ (2 * k)) := by
  revert b k
  refine QStab.HC.cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ (b : α → ℝ) (k : ℕ), ((2 * k - 1)‼ : ℝ) * distinctPowSum b k ≤
      E (fun x => radSum b x ^ (2 * k))) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα b k
    have h1 := hα (b ∘ e) k
    rw [distinctPowSum_comp_equiv e b k] at h1
    have h2 : E (fun x => radSum (b ∘ e) x ^ (2 * k)) = E (fun x => radSum b x ^ (2 * k)) := by
      rw [← QStab.HC.E_comp_equiv e (fun z => radSum b z ^ (2 * k))]
      congr 1; funext x; rw [QStab.HC.radSum_comp_equiv]
    rwa [h2] at h1
  · intro α _ _ _ b k
    rw [distinctPowSum_isEmpty, QStab.HC.E_of_isEmpty _ (fun _ => true)]
    rcases k with _ | k
    · simp [radSum]
    · simp [radSum]
  · intro α _ _ ih b k
    rcases k with _ | k
    · simp [distinctPowSum_zero, E_const]
    · rw [QStab.HC.E_radSum_pow_option, QStab.HC.E_even_part, distinctPowSum_option]
      set b' : α → ℝ := fun i => b (some i)
      -- Keep only the `j = 0` and `j = 1` terms of the nonnegative sum over `j ∈ range (k + 2)`.
      have hterm_nn : ∀ j ∈ Finset.range (k + 2),
          0 ≤ ((2 * (k + 1)).choose (2 * j) * b none ^ (2 * j)) *
            E (fun x => radSum b' x ^ (2 * (k + 1 - j))) := by
        intro j _
        apply mul_nonneg
        · apply mul_nonneg (Nat.cast_nonneg _)
          rw [pow_mul]; positivity
        · apply QStab.HC.E_nonneg_of; intro x; rw [pow_mul]; positivity
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 2) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_range]
        omega
      have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hterm_nn j hj)
      rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)] at hsum_ge
      simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
        Nat.sub_zero, mul_one, Nat.add_sub_cancel] at hsum_ge
      have h0 := ih b' (k + 1)
      have h1 := ih b' k
      have hdfac : ((2 * (k + 1) - 1)‼ : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * ((2 * k - 1)‼ : ℝ) := by
        rcases k with _ | k
        · norm_num
        · have hstep : (2 * (k + 1 + 1) - 1)‼ = (2 * (k + 1) + 1) * (2 * (k + 1) - 1)‼ := by
            rw [show 2 * (k + 1 + 1) - 1 = (2 * k + 1) + 2 by omega,
              show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
              show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
            exact Nat.doubleFactorial_add_two (2 * k + 1)
          exact_mod_cast hstep
      have hch : ((2 * (k + 1)).choose 2 : ℝ) = ((k + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) := by
        exact_mod_cast choose_two_mul_two k
      have hmul : ((2 * (k + 1)).choose 2 : ℝ) * b none ^ 2 *
          (((2 * k - 1)‼ : ℝ) * distinctPowSum b' k) ≤
          ((2 * (k + 1)).choose 2 : ℝ) * b none ^ 2 *
          E (fun x => radSum b' x ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      calc ((2 * (k + 1) - 1)‼ : ℝ) *
            (distinctPowSum b' (k + 1) + ((k + 1 : ℕ) : ℝ) * b none ^ 2 * distinctPowSum b' k)
          = ((2 * (k + 1) - 1)‼ : ℝ) * distinctPowSum b' (k + 1) +
            ((2 * (k + 1)).choose 2 : ℝ) * b none ^ 2 *
              (((2 * k - 1)‼ : ℝ) * distinctPowSum b' k) := by
            rw [hch, hdfac]; ring
        _ ≤ E (fun x => radSum b' x ^ (2 * (k + 1))) +
            ((2 * (k + 1)).choose 2 : ℝ) * b none ^ 2 *
              E (fun x => radSum b' x ^ (2 * k)) := add_le_add h0 hmul
        _ ≤ _ := hsum_ge

/-- Upper bound `distinctPowSum b k ≤ (pow_sum b 2) ^ k`. -/
theorem distinctPowSum_le_pow_sum (b : ι → ℝ) (k : ℕ) :
    distinctPowSum b k ≤ pow_sum b 2 ^ k := by
  classical
  have hpow : pow_sum b 2 ^ k = ∑ f : Fin k → ι, ∏ r : Fin k, b (f r) ^ 2 := by
    unfold pow_sum
    have h := Fintype.prod_sum (fun (_ : Fin k) (i : ι) => b i ^ 2)
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  rw [hpow, distinctPowSum]
  let injSet : Finset (Fin k → ι) := Finset.univ.filter Function.Injective
  have hsub : injSet ⊆ Finset.univ := Finset.filter_subset _ _
  have hle : ∑ f ∈ injSet, ∏ r : Fin k, b (f r) ^ 2 ≤ ∑ f : Fin k → ι, ∏ r : Fin k, b (f r) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _
  refine le_trans ?_ hle
  refine le_of_eq (Finset.sum_bij (fun (f : Fin k ↪ ι) _ => (f : Fin k → ι)) ?_ ?_ ?_ ?_)
  · intro f _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.injective⟩
  · intro f₁ _ f₂ _ h; ext r; exact congrFun h r
  · intro f hf; exact ⟨⟨f, (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

/-- Union-bound collision estimate:
`(pow_sum b 2)^k - distinctPowSum b k ≤ C(k, 2) * pow_sum b 4 * (pow_sum b 2)^(k - 2)` for `k ≥ 2`. -/
theorem pow_sum_sub_distinctPowSum_le (b : ι → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    pow_sum b 2 ^ k - distinctPowSum b k ≤
      (k.choose 2 : ℝ) * pow_sum b 4 * pow_sum b 2 ^ (k - 2) := by
  classical
  have hpow : pow_sum b 2 ^ k = ∑ f : Fin k → ι, ∏ r : Fin k, b (f r) ^ 2 := by
    unfold pow_sum
    have h := Fintype.prod_sum (fun (_ : Fin k) (i : ι) => b i ^ 2)
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  let injSet : Finset (Fin k → ι) := Finset.univ.filter Function.Injective
  let nonInj : Finset (Fin k → ι) := Finset.univ.filter (fun f => ¬ Function.Injective f)
  have hdist : distinctPowSum b k = ∑ f ∈ injSet, ∏ r : Fin k, b (f r) ^ 2 := by
    unfold distinctPowSum
    refine Finset.sum_bij (fun (f : Fin k ↪ ι) _ => (f : Fin k → ι)) ?_ ?_ ?_ ?_
    · intro f _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.injective⟩
    · intro f₁ _ f₂ _ h; ext r; exact congrFun h r
    · intro f hf; exact ⟨⟨f, (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hsplit : pow_sum b 2 ^ k - distinctPowSum b k =
      ∑ f ∈ nonInj, ∏ r : Fin k, b (f r) ^ 2 := by
    rw [hpow, hdist]
    have hsum := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := Function.Injective) (f := fun f : Fin k → ι => ∏ r : Fin k, b (f r) ^ 2)
    linarith
  rw [hsplit]
  -- Pairs `(r₁, r₂)` with `r₁ < r₂` in `Fin k`.
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2
  let coll : (Fin k × Fin k) → Finset (Fin k → ι) :=
    fun p => Finset.univ.filter fun f => f p.1 = f p.2
  have hcover : nonInj ⊆ pairs.biUnion coll := by
    intro f hf
    have hni : ¬ Function.Injective f := (Finset.mem_filter.mp hf).2
    unfold Function.Injective at hni
    push Not at hni
    obtain ⟨r₁, r₂, heq, hne⟩ := hni
    rw [Finset.mem_biUnion]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
    · exact ⟨(r₂, r₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩⟩
  have hcoll_sum : ∀ p ∈ pairs,
      ∑ f ∈ coll p, ∏ r : Fin k, b (f r) ^ 2 = pow_sum b 4 * pow_sum b 2 ^ (k - 2) := by
    intro ⟨r₁, r₂⟩ hp
    have hlt : r₁ < r₂ := (Finset.mem_filter.mp hp).2
    have hne : r₁ ≠ r₂ := ne_of_lt hlt
    let S_rest : Finset (Fin k) := Finset.univ.erase r₂ |>.erase r₁
    have hcard_rest : S_rest.card = k - 2 := by
      have h1 : r₁ ∈ (Finset.univ.erase r₂ : Finset (Fin k)) :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ r₂),
        Finset.card_univ, Fintype.card_fin]
      omega
    -- Bijection between `coll (r₁, r₂)` and `ι × (S_rest → ι)`.
    have hbij : ∑ f ∈ coll (r₁, r₂), ∏ r : Fin k, b (f r) ^ 2 =
        ∑ q : ι × (S_rest → ι), b q.1 ^ 4 * ∏ r : S_rest, b (q.2 r) ^ 2 := by
      refine Finset.sum_bij (fun (f : Fin k → ι) _ => (f r₁, fun r : S_rest => f r.1)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro f₁ hf₁ f₂ hf₂ h
        have h1 := (Finset.mem_filter.mp hf₁).2
        have h2 := (Finset.mem_filter.mp hf₂).2
        have hfst : f₁ r₁ = f₂ r₁ := congrArg Prod.fst h
        have hsnd : (fun r : S_rest => f₁ r.1) = (fun r : S_rest => f₂ r.1) := congrArg Prod.snd h
        funext r
        by_cases hr1 : r = r₁
        · subst hr1; exact hfst
        · by_cases hr2 : r = r₂
          · subst hr2; rw [← h1, ← h2, hfst]
          · have hrS : r ∈ S_rest := Finset.mem_erase.mpr ⟨hr1, Finset.mem_erase.mpr ⟨hr2, Finset.mem_univ _⟩⟩
            exact congrFun hsnd ⟨r, hrS⟩
      · intro ⟨i₀, g⟩ _
        refine ⟨fun r => if h1 : r = r₁ then i₀ else if h2 : r = r₂ then i₀
            else g ⟨r, Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩⟩⟩, ?_, ?_⟩
        · simp [coll, hne.symm]
        · ext
          · simp
          · rename_i r
            have hr1 : r.1 ≠ r₁ := (Finset.mem_erase.mp r.2).1
            have hr2 : r.1 ≠ r₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp r.2).2).1
            simp [hr1, hr2]
      · intro f hf
        have heq : f r₁ = f r₂ := (Finset.mem_filter.mp hf).2
        have h1 : r₁ ∈ (Finset.univ.erase r₂ : Finset (Fin k)) :=
          Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₂),
          ← Finset.mul_prod_erase _ _ h1, ← heq, ← Finset.prod_attach S_rest]
        dsimp only
        rw [← mul_assoc, show b (f r₁) ^ 2 * b (f r₁) ^ 2 = b (f r₁) ^ 4 by ring]
        rfl
    rw [hbij, Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
    congr 1
    have hps := Fintype.prod_sum (fun (_ : S_rest) (i : ι) => b i ^ 2)
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcard_rest, pow_sum] using hps.symm
  have hpairs_card : pairs.card = k.choose 2 := by
    have hbij : pairs.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin k))).card := by
      refine Finset.card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
      · intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
        have h11 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) := heq ▸ Finset.mem_insert_self _ _
        have h12 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h11 h12
        rcases h11 with e1 | e1 <;> rcases h12 with e2 | e2
        · omega
        · exact Prod.ext e1 e2
        · omega
        · omega
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hbiU_le : ∀ s : Finset (Fin k × Fin k),
      ∑ f ∈ s.biUnion coll, ∏ r : Fin k, b (f r) ^ 2 ≤
        ∑ p ∈ s, ∑ f ∈ coll p, ∏ r : Fin k, b (f r) ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hun := Finset.sum_union_inter (s₁ := coll a) (s₂ := s.biUnion coll)
        (f := fun f : Fin k → ι => ∏ r : Fin k, b (f r) ^ 2)
      have hinter : 0 ≤ ∑ f ∈ coll a ∩ s.biUnion coll, ∏ r : Fin k, b (f r) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _
      linarith
  calc ∑ f ∈ nonInj, ∏ r : Fin k, b (f r) ^ 2
      ≤ ∑ f ∈ pairs.biUnion coll, ∏ r : Fin k, b (f r) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => sq_nonneg _
    _ ≤ ∑ p ∈ pairs, ∑ f ∈ coll p, ∏ r : Fin k, b (f r) ^ 2 := hbiU_le pairs
    _ = ∑ _p ∈ pairs, (pow_sum b 4 * pow_sum b 2 ^ (k - 2)) :=
        Finset.sum_congr rfl hcoll_sum
    _ = (k.choose 2 : ℝ) * pow_sum b 4 * pow_sum b 2 ^ (k - 2) := by
        rw [Finset.sum_const, hpairs_card, nsmul_eq_mul]; ring

/-- Lower bound on Rademacher even moments for bounded coefficients `|b i| ≤ B`:
`E[Y^{2k}] ≥ (2k - 1)!! · (v^k - C(k, 2) B² v^{k-1})` for `k ≥ 2`. -/
theorem E_radSum_pow_ge_lower (b : ι → ℝ) {B : ℝ} (hB : ∀ i, |b i| ≤ B) {k : ℕ} (hk : 2 ≤ k) :
    ((2 * k - 1)‼ : ℝ) * (pow_sum b 2 ^ k - (k.choose 2 : ℝ) * B ^ 2 * pow_sum b 2 ^ (k - 1)) ≤
      E (fun x => radSum b x ^ (2 * k)) := by
  have hs2 : pow_sum b 4 ≤ B ^ 2 * pow_sum b 2 := by
    unfold pow_sum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : b i ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (b i)]
      exact sq_le_sq' (by linarith [abs_nonneg (b i), hB i]) (hB i)
    have : b i ^ 4 = b i ^ 2 * b i ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  have hv0 : 0 ≤ pow_sum b 2 := QStab.HC.pow_sum_two_nonneg b
  have hcol := pow_sum_sub_distinctPowSum_le b hk
  have hpow_split : pow_sum b 2 ^ (k - 1) = pow_sum b 2 * pow_sum b 2 ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have hdist_ge : pow_sum b 2 ^ k - (k.choose 2 : ℝ) * B ^ 2 * pow_sum b 2 ^ (k - 1) ≤
      distinctPowSum b k := by
    have h1 : (k.choose 2 : ℝ) * pow_sum b 4 * pow_sum b 2 ^ (k - 2) ≤
        (k.choose 2 : ℝ) * B ^ 2 * pow_sum b 2 ^ (k - 1) := by
      rw [hpow_split]
      have : (k.choose 2 : ℝ) * B ^ 2 * (pow_sum b 2 * pow_sum b 2 ^ (k - 2)) =
          (k.choose 2 : ℝ) * (B ^ 2 * pow_sum b 2) * pow_sum b 2 ^ (k - 2) := by ring
      rw [this]
      gcongr
    linarith
  exact le_trans (mul_le_mul_of_nonneg_left hdist_ge (Nat.cast_nonneg _))
    (E_radSum_pow_ge_distinctPowSum b k)

end RadMoments

/-! ## Part 3: Unified 2-Point Log-Sobolev Calculus (Forward & Reverse HC) -/

section TwoPointCalculus

/-- `t ≤ sinh t` for `t ≥ 0`. -/
lemma le_sinh_of_nonneg {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  have hmono : MonotoneOn (fun x => Real.sinh x - x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · exact (Real.differentiable_sinh.sub differentiable_id).differentiableOn
    · intro x _
      have hd : HasDerivAt (fun x => Real.sinh x - x) (Real.cosh x - 1) x :=
        (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      rw [hd.deriv]
      linarith [Real.one_le_cosh x]
  have h := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr ht) ht
  simp only [Real.sinh_zero, sub_zero] at h
  linarith

/-- `sinh t ≤ t * cosh t` for `t ≥ 0`. -/
lemma sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) : Real.sinh t ≤ t * Real.cosh t := by
  have hmono : MonotoneOn (fun x => x * Real.cosh x - Real.sinh x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
    · exact ((differentiable_id.mul Real.differentiable_cosh).sub Real.differentiable_sinh).differentiableOn
    · intro x hx
      have hd : HasDerivAt (fun x => x * Real.cosh x - Real.sinh x)
          (1 * Real.cosh x + x * Real.sinh x - Real.cosh x) x :=
        ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
      rw [hd.deriv]
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      have hs0 : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx0
      nlinarith
  have h := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr ht) ht
  simp only [zero_mul, Real.sinh_zero, sub_zero] at h
  linarith

/-- Gross's 2-point Log-Sobolev inequality:
`z * tanh z - log (cosh z) ≤ 1 - 1 / cosh z` for all `z ≥ 0`. -/
lemma gross_two_point_lsi {z : ℝ} (hz : 0 ≤ z) :
    z * Real.tanh z - Real.log (Real.cosh z) ≤ 1 - 1 / Real.cosh z := by
  let F : ℝ → ℝ := fun x => 1 - (Real.cosh x)⁻¹ - x * (Real.sinh x / Real.cosh x) + Real.log (Real.cosh x)
  have hderiv : ∀ x : ℝ, HasDerivAt F ((Real.sinh x - x) / Real.cosh x ^ 2) x := by
    intro x
    have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have h1 : HasDerivAt (fun x => 1 - (Real.cosh x)⁻¹) (Real.sinh x / Real.cosh x ^ 2) x := by
      refine (((Real.hasDerivAt_cosh x).inv hc).const_sub (1 : ℝ)).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun x => x * (Real.sinh x / Real.cosh x))
        (1 * (Real.sinh x / Real.cosh x) +
          x * ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2)) x :=
      (hasDerivAt_id x).mul ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc)
    have h3 : HasDerivAt (fun x => Real.log (Real.cosh x)) (Real.sinh x / Real.cosh x) x :=
      (Real.hasDerivAt_cosh x).log hc
    have h4 := (h1.sub h2).add h3
    refine h4.congr_deriv ?_
    have hcs := Real.cosh_sq_sub_sinh_sq x
    field_simp [hc]
    linear_combination -x * hcs
  have hmono : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt).continuousOn
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x).deriv]
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      exact div_nonneg (sub_nonneg.mpr (le_sinh_of_nonneg hx0)) (sq_nonneg _)
  have h := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hz) hz
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0] at h
  have htanh : Real.tanh z = Real.sinh z / Real.cosh z := Real.tanh_eq_sinh_div_cosh z
  rw [htanh, one_div]
  linarith

/-- On `(0, ∞)`, `t ↦ log (sinh t / t)` is nondecreasing and convex. -/
lemma log_sinh_div_monotoneOn_and_convexOn :
    MonotoneOn (fun t : ℝ => Real.log (Real.sinh t / t)) (Set.Ioi 0) ∧
    ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ => Real.log (Real.sinh t / t)) := by
  let L : ℝ → ℝ := fun t => Real.log (Real.sinh t / t)
  let L' : ℝ → ℝ := fun t => Real.cosh t / Real.sinh t - t⁻¹
  have hL : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt L (L' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hs0 : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr ht).ne'
    have hq : Real.sinh t / t ≠ 0 := div_ne_zero hs0 ht0
    have hd : HasDerivAt (fun x => Real.sinh x / x) ((Real.cosh t * t - Real.sinh t * 1) / t ^ 2) t :=
      (Real.hasDerivAt_sinh t).div (hasDerivAt_id t) ht0
    refine (hd.log hq).congr_deriv ?_
    dsimp [L']
    field_simp [ht0, hs0]
  have hL' : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt L' (1 / t ^ 2 - 1 / Real.sinh t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hs0 : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr ht).ne'
    have h1 : HasDerivAt (fun x => Real.cosh x / Real.sinh x)
        ((Real.sinh t * Real.sinh t - Real.cosh t * Real.cosh t) / Real.sinh t ^ 2) t :=
      (Real.hasDerivAt_cosh t).div (Real.hasDerivAt_sinh t) hs0
    have h2 : HasDerivAt (fun x => x⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0
    refine (h1.sub h2).congr_deriv ?_
    have hcs := Real.cosh_sq_sub_sinh_sq t
    field_simp [ht0, hs0]
    nlinarith
  have hL'_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ L' t := by
    intro t ht
    have hs : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
    have hle := sinh_le_mul_cosh (le_of_lt ht)
    dsimp [L']
    rw [sub_nonneg, inv_eq_one_div, div_le_div_iff₀ ht hs]
    linarith
  have hL''_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ 1 / t ^ 2 - 1 / Real.sinh t ^ 2 := by
    intro t ht
    have ht0 : 0 < t := ht
    have hs : t ≤ Real.sinh t := le_sinh_of_nonneg (le_of_lt ht0)
    have hsq : t ^ 2 ≤ Real.sinh t ^ 2 := sq_le_sq' (by linarith) hs
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (sq_pos_of_pos ht0) hsq
  have hmonoL : MonotoneOn L (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun t ht => (hL t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hL t (by simpa [interior_Ioi] using ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioi (0 : ℝ) := by simpa [interior_Ioi] using ht
      rw [(hL t ht').deriv]
      exact hL'_nn t ht'
  have hmonoL' : MonotoneOn L' (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun t ht => (hL' t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hL' t (by simpa [interior_Ioi] using ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioi (0 : ℝ) := by simpa [interior_Ioi] using ht
      rw [(hL' t ht').deriv]
      exact hL''_nn t ht'
  have hconv : ConvexOn ℝ (Set.Ioi 0) L := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0) ?_ ?_ ?_
    · exact fun t ht => (hL t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hL t (by simpa [interior_Ioi] using ht)).differentiableAt.differentiableWithinAt
    · intro x hx y hy hxy
      have hx' : x ∈ Set.Ioi (0 : ℝ) := by simpa [interior_Ioi] using hx
      have hy' : y ∈ Set.Ioi (0 : ℝ) := by simpa [interior_Ioi] using hy
      rw [(hL x hx').deriv, (hL y hy').deriv]
      exact hmonoL' hx' hy' hxy
  exact ⟨hmonoL, hconv⟩

/-- Key hyperbolic midpoint inequality (holds for ALL `q > 0, q ≠ 1` and `w > 0`):
`2 sinh²(q w / 2) ≤ (q² / (2 (q - 1))) sinh w sinh((q - 1) w)`. -/
lemma sinh_midpoint_ineq {q w : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (hw : 0 < w) :
    2 * Real.sinh (q * w / 2) ^ 2 ≤ q ^ 2 / (2 * (q - 1)) * (Real.sinh w * Real.sinh ((q - 1) * w)) := by
  obtain ⟨hmono, hconv⟩ := log_sinh_div_monotoneOn_and_convexOn
  set a : ℝ := w
  set b : ℝ := (q - 1) * w
  have ha_pos : 0 < |a| := abs_pos.mpr (ne_of_gt hw)
  have hb_ne : b ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hq1) (ne_of_gt hw)
  have hb_pos : 0 < |b| := abs_pos.mpr hb_ne
  have hmid_pos : 0 < q * w / 2 := by positivity
  have hle_mid : q * w / 2 ≤ (|a| + |b|) / 2 := by
    have : q * w = a + b := by dsimp [a, b]; ring
    rw [this]
    linarith [le_abs_self a, le_abs_self b]
  have h1 : Real.log (Real.sinh (q * w / 2) / (q * w / 2)) ≤
      Real.log (Real.sinh ((|a| + |b|) / 2) / ((|a| + |b|) / 2)) :=
    hmono hmid_pos (div_pos (add_pos ha_pos hb_pos) (by norm_num)) hle_mid
  have h2 : Real.log (Real.sinh ((|a| + |b|) / 2) / ((|a| + |b|) / 2)) ≤
      (1 / 2 : ℝ) * Real.log (Real.sinh |a| / |a|) + (1 / 2 : ℝ) * Real.log (Real.sinh |b| / |b|) := by
    have hc := hconv.2 ha_pos hb_pos (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simpa [smul_eq_mul, div_eq_mul_inv, add_mul, mul_comm] using hc
  have hlog : 2 * Real.log (Real.sinh (q * w / 2) / (q * w / 2)) ≤
      Real.log (Real.sinh |a| / |a|) + Real.log (Real.sinh |b| / |b|) := by linarith
  have hpos_m : 0 < Real.sinh (q * w / 2) / (q * w / 2) :=
    div_pos (Real.sinh_pos_iff.mpr hmid_pos) hmid_pos
  have hpos_a : 0 < Real.sinh |a| / |a| := div_pos (Real.sinh_pos_iff.mpr ha_pos) ha_pos
  have hpos_b : 0 < Real.sinh |b| / |b| := div_pos (Real.sinh_pos_iff.mpr hb_pos) hb_pos
  have hexp := Real.exp_le_exp.mpr hlog
  rw [show 2 * Real.log (Real.sinh (q * w / 2) / (q * w / 2)) =
      Real.log ((Real.sinh (q * w / 2) / (q * w / 2)) ^ 2) by
        rw [Real.log_pow]; ring,
    ← Real.log_mul hpos_a.ne' hpos_b.ne',
    Real.exp_log (sq_pos_of_pos hpos_m),
    Real.exp_log (mul_pos hpos_a hpos_b)] at hexp
  have heven : ∀ t : ℝ, t ≠ 0 → Real.sinh |t| / |t| = Real.sinh t / t := by
    intro t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · rw [abs_of_neg hlt, Real.sinh_neg, neg_div_neg_eq]
    · rw [abs_of_pos hgt]
  rw [heven a (ne_of_gt hw), heven b hb_ne] at hexp
  have hscale : 0 < (q * w) ^ 2 / 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt hscale)
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hw0 : w ≠ 0 := ne_of_gt hw
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hlhs : (q * w) ^ 2 / 2 * (Real.sinh (q * w / 2) / (q * w / 2)) ^ 2 =
      2 * Real.sinh (q * w / 2) ^ 2 := by field_simp [hq0, hw0]
  have hrhs : (q * w) ^ 2 / 2 * (Real.sinh a / a * (Real.sinh b / b)) =
      q ^ 2 / (2 * (q - 1)) * (Real.sinh w * Real.sinh ((q - 1) * w)) := by
    dsimp [a, b]; field_simp [hq1', hw0]
  linarith

/-- Core 2-point derivative sign: along the hypercontractive curve `|s - 1| y^2 = C`,
`ψ(s) = (1/s) log (((1+y)^s + (1-y)^s) / 2)` has nonpositive derivative for `s > 0, s ≠ 1`
whenever `y ∈ (0, 1)`. -/
lemma two_point_psi_deriv_nonpos {s y : ℝ} (hs : 0 < s) (hs1 : s ≠ 1)
    (hy0 : 0 < y) (hy1 : y < 1) :
    let a := 1 + y
    let b := 1 - y
    let Z := (a ^ s + b ^ s) / 2
    let θ := a ^ s / (a ^ s + b ^ s)
    let y' := -y / (2 * (s - 1))
    s * (θ * Real.log a + (1 - θ) * Real.log b + s * y' * (θ / a - (1 - θ) / b)) - Real.log Z ≤ 0 := by
  intro a b Z θ y'
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have has : 0 < a ^ s := Real.rpow_pos_of_pos ha s
  have hbs : 0 < b ^ s := Real.rpow_pos_of_pos hb s
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hab : 0 < a ^ s + b ^ s := by positivity
  -- Set `u = a / b = (1 + y) / (1 - y) > 1`, and `w = (1/2) log u > 0`.
  set u : ℝ := a / b
  have hu1 : 1 < u := (one_lt_div hb).mpr (by dsimp [a, b]; linarith)
  have hu0 : 0 < u := by linarith
  set w : ℝ := Real.log u / 2
  have hw : 0 < w := div_pos (Real.log_pos hu1) (by norm_num)
  have he2w : Real.exp (2 * w) = u := by
    rw [show 2 * w = Real.log u by dsimp [w]; ring, Real.exp_log hu0]
  have hus : u ^ s = Real.exp (2 * (s * w)) := by
    rw [← he2w, ← Real.exp_mul]; congr 1; ring
  have hθ_eq : θ = Real.exp (s * w) / (2 * Real.cosh (s * w)) := by
    have h1 : θ = u ^ s / (u ^ s + 1) := by
      dsimp [θ, u]
      rw [Real.div_rpow ha.le hb.le]
      field_simp [hbs.ne', hab.ne']
    rw [h1, hus, Real.cosh_eq]
    have hpos : 0 < Real.exp (s * w) := Real.exp_pos _
    have hsq : Real.exp (2 * (s * w)) = Real.exp (s * w) * Real.exp (s * w) := by
      rw [← Real.exp_add]; congr 1; ring
    have hneg : Real.exp (-(s * w)) = (Real.exp (s * w))⁻¹ := Real.exp_neg _
    rw [hsq, hneg]
    field_simp [hpos.ne']
  have h1θ_eq : 1 - θ = Real.exp (-(s * w)) / (2 * Real.cosh (s * w)) := by
    rw [hθ_eq, Real.cosh_eq]
    have hpos : 0 < Real.exp (s * w) := Real.exp_pos _
    have hneg : Real.exp (-(s * w)) = (Real.exp (s * w))⁻¹ := Real.exp_neg _
    rw [hneg]; field_simp [hpos.ne']; ring
  -- Part 1: entropy term `s (θ log a + (1-θ) log b) - log Z = s w tanh(s w) - log(cosh(s w))`
  have hent : s * (θ * Real.log a + (1 - θ) * Real.log b) - Real.log Z =
      (s * w) * Real.tanh (s * w) - Real.log (Real.cosh (s * w)) := by
    have hlog_a : s * Real.log a = Real.log (2 * Z) + Real.log θ := by
      have hθp : 0 < θ := div_pos has hab
      have h2Z : 2 * Z * θ = a ^ s := by dsimp [Z, θ]; field_simp [hab.ne']
      rw [← Real.log_mul (by positivity) hθp.ne', h2Z, Real.log_rpow ha]
    have hlog_b : s * Real.log b = Real.log (2 * Z) + Real.log (1 - θ) := by
      have h1θ : 1 - θ = b ^ s / (a ^ s + b ^ s) := by dsimp [θ]; field_simp [hab.ne']; ring
      have h1θp : 0 < 1 - θ := by rw [h1θ]; exact div_pos hbs hab
      have h2Z : 2 * Z * (1 - θ) = b ^ s := by rw [h1θ]; dsimp [Z]; field_simp [hab.ne']
      rw [← Real.log_mul (by positivity) h1θp.ne', h2Z, Real.log_rpow hb]
    have hkl : s * (θ * Real.log a + (1 - θ) * Real.log b) - Real.log Z =
        Real.log 2 + θ * Real.log θ + (1 - θ) * Real.log (1 - θ) := by
      have h2Z : Real.log (2 * Z) = Real.log 2 + Real.log Z := Real.log_mul (by norm_num) hZ.ne'
      calc s * (θ * Real.log a + (1 - θ) * Real.log b) - Real.log Z
          = θ * (s * Real.log a) + (1 - θ) * (s * Real.log b) - Real.log Z := by ring
        _ = θ * (Real.log (2 * Z) + Real.log θ) + (1 - θ) * (Real.log (2 * Z) + Real.log (1 - θ)) - Real.log Z := by
            rw [hlog_a, hlog_b]
        _ = Real.log (2 * Z) - Real.log Z + θ * Real.log θ + (1 - θ) * Real.log (1 - θ) := by ring
        _ = Real.log 2 + θ * Real.log θ + (1 - θ) * Real.log (1 - θ) := by rw [h2Z]; ring
    rw [hkl, h1θ_eq, hθ_eq]
    have hcpos : 0 < Real.cosh (s * w) := Real.cosh_pos _
    have h2c : (2 * Real.cosh (s * w)) ≠ 0 := by positivity
    rw [Real.log_div (Real.exp_pos _).ne' h2c, Real.log_div (Real.exp_pos _).ne' h2c,
      Real.log_exp, Real.log_exp, Real.log_mul (by norm_num) hcpos.ne',
      Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : 0 < Real.exp (s * w) := Real.exp_pos _
    have hneg : Real.exp (-(s * w)) = (Real.exp (s * w))⁻¹ := Real.exp_neg _
    rw [hneg]
    field_simp [hpos.ne']
    ring
  -- Part 2: drift term `s^2 y' (θ/a - (1-θ)/b) = -(s^2/(2(s-1))) sinh w sinh((s-1)w) / cosh(sw)`
  have hdrift : s * (s * y' * (θ / a - (1 - θ) / b)) =
      -(s ^ 2 / (2 * (s - 1)) * (Real.sinh w * Real.sinh ((s - 1) * w)) / Real.cosh (s * w)) := by
    have hu1p : u + 1 ≠ 0 := by linarith
    have hb_ne : 1 - y ≠ 0 := by linarith
    have hub : u + 1 = 2 / b := by
      dsimp [u, a, b]; field_simp [hb_ne]; ring
    have hy_u : y = (u - 1) / (u + 1) := by
      rw [hub]; dsimp [u, a, b]; field_simp [hb_ne]; ring
    have ha_u : a = 2 * u / (u + 1) := by
      rw [hub]; dsimp [u]; field_simp [hb.ne']
    have hb_u : b = 2 / (u + 1) := by
      rw [hub]; field_simp [hb.ne']
    have h1θ : 1 - θ = b ^ s / (a ^ s + b ^ s) := by dsimp [θ]; field_simp [hab.ne']; ring
    have hbr : θ / a - (1 - θ) / b = (u + 1) * (u ^ (s - 1) - 1) / (2 * (u ^ s + 1)) := by
      have hus1 : u ^ (s - 1) = u ^ s / u := by
        rw [Real.rpow_sub hu0, Real.rpow_one]
      have hdiv : a ^ s / b ^ s = u ^ s := (Real.div_rpow ha.le hb.le s).symm
      have hus1p : u ^ s + 1 ≠ 0 := by positivity
      have hθu : θ = u ^ s / (u ^ s + 1) := by
        dsimp [θ]; rw [← hdiv]; field_simp [hbs.ne', hab.ne']
      have h1θu : 1 - θ = 1 / (u ^ s + 1) := by
        rw [h1θ, ← hdiv]; field_simp [hbs.ne', hab.ne']
      rw [h1θu, hθu, ha_u, hb_u, hus1]
      field_simp [hu0.ne', hu1p, hus1p]
    have hfrac : (u - 1) * (u ^ (s - 1) - 1) / (u ^ s + 1) =
        2 * Real.sinh w * Real.sinh ((s - 1) * w) / Real.cosh (s * w) := by
      have hus1 : u ^ (s - 1) = Real.exp (2 * ((s - 1) * w)) := by
        rw [← he2w, ← Real.exp_mul]; congr 1; ring
      rw [hus1, hus, ← he2w, Real.sinh_eq, Real.sinh_eq, Real.cosh_eq]
      have h1 : Real.exp (2 * w) = Real.exp w * Real.exp w := by rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (2 * ((s - 1) * w)) = Real.exp ((s - 1) * w) * Real.exp ((s - 1) * w) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (2 * (s * w)) = Real.exp (s * w) * Real.exp (s * w) := by
        rw [← Real.exp_add]; congr 1; ring
      have h4 : Real.exp (s * w) = Real.exp w * Real.exp ((s - 1) * w) := by
        rw [← Real.exp_add]; congr 1; ring
      have hp1 : Real.exp w ≠ 0 := (Real.exp_pos _).ne'
      have hp2 : Real.exp ((s - 1) * w) ≠ 0 := (Real.exp_pos _).ne'
      have hp3 : Real.exp (s * w) ≠ 0 := (Real.exp_pos _).ne'
      rw [h1, h2, h3, Real.exp_neg, Real.exp_neg, Real.exp_neg]
      field_simp [hp1, hp2, hp3]
      rw [h4]
      ring
    have hgoal_eq : s * (s * y' * (θ / a - (1 - θ) / b)) =
        -(s ^ 2 / (4 * (s - 1)) * ((u - 1) * (u ^ (s - 1) - 1) / (u ^ s + 1))) := by
      rw [hbr]
      dsimp [y']
      rw [hy_u]
      have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have hus1p : u ^ s + 1 ≠ 0 := by positivity
      field_simp [hu1p, hs1', hus1p]
      ring
    rw [hgoal_eq, hfrac]
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hc0 : Real.cosh (s * w) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [hs1', hc0]
    ring
  -- Combine Part 1 + Part 2 with Gross LSI + hyperbolic midpoint inequality!
  have hsum : s * (θ * Real.log a + (1 - θ) * Real.log b + s * y' * (θ / a - (1 - θ) / b)) - Real.log Z =
      ((s * w) * Real.tanh (s * w) - Real.log (Real.cosh (s * w))) -
      (s ^ 2 / (2 * (s - 1)) * (Real.sinh w * Real.sinh ((s - 1) * w)) / Real.cosh (s * w)) := by
    have : s * (θ * Real.log a + (1 - θ) * Real.log b + s * y' * (θ / a - (1 - θ) / b)) - Real.log Z =
        (s * (θ * Real.log a + (1 - θ) * Real.log b) - Real.log Z) +
        s * (s * y' * (θ / a - (1 - θ) / b)) := by ring
    rw [this, hent, hdrift]
    ring
  rw [hsum, sub_nonpos]
  have hlsi := gross_two_point_lsi (by positivity : 0 ≤ s * w)
  have h2sh : 2 * Real.sinh (s * w / 2) ^ 2 = Real.cosh (s * w) - 1 := by
    rw [Real.sinh_eq, Real.cosh_eq]
    have h1 : Real.exp (s * w / 2) ^ 2 = Real.exp (s * w) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(s * w / 2)) ^ 2 = Real.exp (-(s * w)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (s * w / 2) * Real.exp (-(s * w / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [h1, h2, h3]
  have hmid := sinh_midpoint_ineq hs hs1 hw
  have hcpos : 0 < Real.cosh (s * w) := Real.cosh_pos _
  calc (s * w) * Real.tanh (s * w) - Real.log (Real.cosh (s * w))
      ≤ 1 - 1 / Real.cosh (s * w) := hlsi
    _ = 2 * Real.sinh (s * w / 2) ^ 2 / Real.cosh (s * w) := by
        rw [h2sh]; field_simp [hcpos.ne']
    _ ≤ s ^ 2 / (2 * (s - 1)) * (Real.sinh w * Real.sinh ((s - 1) * w)) / Real.cosh (s * w) :=
        div_le_div_of_nonneg_right hmid hcpos.le

/-- Monotonicity of `t ↦ ((1 + t)^q + (1 - t)^q) / 2` on `[0, 1]`:
nondecreasing for `q ≥ 1`, nonincreasing for `0 < q ≤ 1`. -/
lemma even_rpow_monotoneOn {q : ℝ} (hq : 1 ≤ q) :
    MonotoneOn (fun t : ℝ => ((1 + t) ^ q + (1 - t) ^ q) / 2) (Set.Icc 0 1) := by
  have hcont : ContinuousOn (fun t : ℝ => ((1 + t) ^ q + (1 - t) ^ q) / 2) (Set.Icc 0 1) := by
    have hq0 : 0 ≤ q := by linarith
    exact (((continuous_const.add continuous_id).rpow_const fun _ => Or.inr hq0).add
      ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hq0)).div_const 2 |>.continuousOn
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => ((1 + x) ^ q + (1 - x) ^ q) / 2)
        (q / 2 * ((1 + t) ^ (q - 1) - (1 - t) ^ (q - 1))) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => (1 + x) ^ q) (q * (1 + t) ^ (q - 1) * 1) t :=
      (((hasDerivAt_id' t).const_add 1).rpow_const (Or.inl (by linarith [ht.1]))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ q) (q * (1 - t) ^ (q - 1) * (-1)) t :=
      (((hasDerivAt_id' t).const_sub 1).rpow_const (Or.inl (by linarith [ht.2]))).congr_deriv (by ring)
    refine ((h1.add h2).div_const 2).congr_deriv ?_
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
  · intro t ht
    rw [interior_Icc] at ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t ht).deriv]
    have hle : (1 - t) ^ (q - 1) ≤ (1 + t) ^ (q - 1) :=
      Real.rpow_le_rpow (by linarith [ht.2]) (by linarith [ht.1]) (by linarith)
    exact mul_nonneg (by linarith) (sub_nonneg.mpr hle)

lemma even_rpow_antitoneOn {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    AntitoneOn (fun t : ℝ => ((1 + t) ^ q + (1 - t) ^ q) / 2) (Set.Icc 0 1) := by
  have hcont : ContinuousOn (fun t : ℝ => ((1 + t) ^ q + (1 - t) ^ q) / 2) (Set.Icc 0 1) := by
    exact (((continuous_const.add continuous_id).rpow_const fun _ => Or.inr hq0.le).add
      ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hq0.le)).div_const 2 |>.continuousOn
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => ((1 + x) ^ q + (1 - x) ^ q) / 2)
        (q / 2 * ((1 + t) ^ (q - 1) - (1 - t) ^ (q - 1))) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => (1 + x) ^ q) (q * (1 + t) ^ (q - 1) * 1) t :=
      (((hasDerivAt_id' t).const_add 1).rpow_const (Or.inl (by linarith [ht.1]))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ q) (q * (1 - t) ^ (q - 1) * (-1)) t :=
      (((hasDerivAt_id' t).const_sub 1).rpow_const (Or.inl (by linarith [ht.2]))).congr_deriv (by ring)
    refine ((h1.add h2).div_const 2).congr_deriv ?_
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont
  · intro t ht
    rw [interior_Icc] at ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t ht).deriv]
    have hle : (1 + t) ^ (q - 1) ≤ (1 - t) ^ (q - 1) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [ht.2]) (by linarith [ht.1]) (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hle)

/-- Antitonicity of `ψ(s) = (1/s) log (((1 + y(s))^s + (1 - y(s))^s) / 2)` along `y(s) = √(C / (s - 1))`
for `s ∈ [p, q]` (`1 < p < q`) and `C = (p - 1) x²` (`x ∈ (0, 1)`). -/
lemma psi_forward_le {p q x : ℝ} (hp : 1 < p) (hpq : p < q) (hx0 : 0 < x) (hx1 : x < 1) :
    let r := Real.sqrt ((p - 1) / (q - 1))
    (((1 + r * x) ^ q + (1 - r * x) ^ q) / 2) ^ (1 / q) ≤
      (((1 + x) ^ p + (1 - x) ^ p) / 2) ^ (1 / p) := by
  intro r
  set C : ℝ := (p - 1) * x ^ 2
  have hC : 0 < C := mul_pos (by linarith) (sq_pos_of_pos hx0)
  let y : ℝ → ℝ := fun s => Real.sqrt (C / (s - 1))
  let Z : ℝ → ℝ := fun s => ((1 + y s) ^ s + (1 - y s) ^ s) / 2
  let ψ : ℝ → ℝ := fun s => Real.log (Z s) / s
  have hy_bounds : ∀ s ∈ Set.Icc p q, 0 < y s ∧ y s < 1 := by
    intro s hs
    have hs1 : 0 < s - 1 := by linarith [hs.1]
    have hpos : 0 < C / (s - 1) := div_pos hC hs1
    have hle : C / (s - 1) ≤ x ^ 2 := by
      rw [div_le_iff₀ hs1]
      dsimp [C]; nlinarith [hs.1, sq_nonneg x]
    refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
    calc y s ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt hle
      _ = x := Real.sqrt_sq hx0.le
      _ < 1 := hx1
  have hderiv : ∀ s ∈ Set.Icc p q,
      HasDerivAt ψ ((s * ((1 + y s) ^ s / ((1 + y s) ^ s + (1 - y s) ^ s) * Real.log (1 + y s) +
          (1 - (1 + y s) ^ s / ((1 + y s) ^ s + (1 - y s) ^ s)) * Real.log (1 - y s) +
          s * (-y s / (2 * (s - 1))) *
            ((1 + y s) ^ s / ((1 + y s) ^ s + (1 - y s) ^ s) / (1 + y s) -
             (1 - (1 + y s) ^ s / ((1 + y s) ^ s + (1 - y s) ^ s)) / (1 - y s))) -
          Real.log (Z s)) / s ^ 2) s := by
    intro s hs
    obtain ⟨hy0, hy1⟩ := hy_bounds s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hs1 : 0 < s - 1 := by linarith [hs.1]
    have ha : 0 < 1 + y s := by linarith
    have hb : 0 < 1 - y s := by linarith
    have hysq : y s ^ 2 = C / (s - 1) := Real.sq_sqrt (div_nonneg hC.le hs1.le)
    have hdy : HasDerivAt y (-y s / (2 * (s - 1))) s := by
      have hdiv : HasDerivAt (fun t => C / (t - 1)) (-C / (s - 1) ^ 2) s := by
        have h1 : HasDerivAt (fun t => t - 1) 1 s := (hasDerivAt_id s).sub_const 1
        refine ((hasDerivAt_const s C).div h1 hs1.ne').congr_deriv ?_
        ring
      refine (hdiv.sqrt (div_pos hC hs1).ne').congr_deriv ?_
      have hys_ne : y s ≠ 0 := hy0.ne'
      have hsq_eq : Real.sqrt (C / (s - 1)) = y s := rfl
      rw [hsq_eq]
      have hCeq : C = y s ^ 2 * (s - 1) := by rw [hysq, div_mul_cancel₀ _ hs1.ne']
      rw [hCeq]; field_simp [hs1.ne', hys_ne]
    have hda : HasDerivAt (fun t => (1 + y t) ^ t)
        ((1 + y s) ^ s * (Real.log (1 + y s) + s * (-y s / (2 * (s - 1))) / (1 + y s))) s := by
      refine ((hdy.const_add (1 : ℝ)).rpow (hasDerivAt_id s) ha).congr_deriv ?_
      have h1 : (1 + y s) ^ (s - 1) = (1 + y s) ^ s / (1 + y s) := by
        rw [Real.rpow_sub ha, Real.rpow_one]
      simp only [id_eq]; rw [h1]; field_simp [ha.ne']; ring
    have hdb : HasDerivAt (fun t => (1 - y t) ^ t)
        ((1 - y s) ^ s * (Real.log (1 - y s) - s * (-y s / (2 * (s - 1))) / (1 - y s))) s := by
      refine ((hdy.const_sub (1 : ℝ)).rpow (hasDerivAt_id s) hb).congr_deriv ?_
      have h1 : (1 - y s) ^ (s - 1) = (1 - y s) ^ s / (1 - y s) := by
        rw [Real.rpow_sub hb, Real.rpow_one]
      simp only [id_eq]; rw [h1]; field_simp [hb.ne']; ring
    have hZpos : 0 < Z s := by
      dsimp [Z]; exact div_pos (add_pos (Real.rpow_pos_of_pos ha s) (Real.rpow_pos_of_pos hb s)) (by norm_num)
    have hdZ : HasDerivAt Z
        (((1 + y s) ^ s * (Real.log (1 + y s) + s * (-y s / (2 * (s - 1))) / (1 + y s)) +
          (1 - y s) ^ s * (Real.log (1 - y s) - s * (-y s / (2 * (s - 1))) / (1 - y s))) / 2) s :=
      (hda.add hdb).div_const 2
    have hdlogZ := hdZ.log hZpos.ne'
    refine (hdlogZ.div (hasDerivAt_id s) hs0.ne').congr_deriv ?_
    have hab : (1 + y s) ^ s + (1 - y s) ^ s ≠ 0 :=
      (add_pos (Real.rpow_pos_of_pos ha s) (Real.rpow_pos_of_pos hb s)).ne'
    simp only [id_eq]
    dsimp only [Z]
    field_simp [hs0.ne', hab, ha.ne', hb.ne']
    ring
  have hanti : AntitoneOn ψ (Set.Icc p q) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc p q)
    · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hderiv s hs').deriv]
      obtain ⟨hy0, hy1⟩ := hy_bounds s hs'
      have hnum := two_point_psi_deriv_nonpos (s := s) (y := y s)
        (by linarith [hs'.1]) (ne_of_gt (by linarith [hs'.1])) hy0 hy1
      exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg s)
  have hle := hanti (Set.left_mem_Icc.mpr hpq.le) (Set.right_mem_Icc.mpr hpq.le) hpq.le
  have hyp : y p = x := by
    dsimp [y, C]
    rw [mul_div_cancel_left₀ _ (by linarith : p - 1 ≠ 0), Real.sqrt_sq hx0.le]
  have hyq : y q = r * x := by
    dsimp [y, C, r]
    rw [show (p - 1) * x ^ 2 / (q - 1) = (p - 1) / (q - 1) * x ^ 2 by ring,
      Real.sqrt_mul (div_nonneg (by linarith) (by linarith)), Real.sqrt_sq hx0.le]
  have hZq_pos : 0 < ((1 + r * x) ^ q + (1 - r * x) ^ q) / 2 := by
    obtain ⟨hy0, hy1⟩ := hy_bounds q (Set.right_mem_Icc.mpr hpq.le)
    rw [hyq] at hy0 hy1
    exact div_pos (add_pos (Real.rpow_pos_of_pos (by linarith) q) (Real.rpow_pos_of_pos (by linarith) q)) (by norm_num)
  have hZp_pos : 0 < ((1 + x) ^ p + (1 - x) ^ p) / 2 :=
    div_pos (add_pos (Real.rpow_pos_of_pos (by linarith) p) (Real.rpow_pos_of_pos (by linarith) p)) (by norm_num)
  have hexp := Real.exp_le_exp.mpr hle
  dsimp [ψ, Z] at hexp
  rw [hyq, hyp] at hexp
  rw [Real.rpow_def_of_pos hZq_pos, Real.rpow_def_of_pos hZp_pos]
  simpa [div_eq_mul_inv] using hexp

/-- Antitonicity of `ψ(s) = (1/s) log (((1 + y(s))^s + (1 - y(s))^s) / 2)` along `y(s) = √(C / (1 - s))`
for `s ∈ [q, p]` (`0 < q < p < 1`) and `C = (1 - p) x²` (`x ∈ (0, 1)`). -/
lemma psi_reverse_ge {q p x : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1) (hx0 : 0 < x) (hx1 : x < 1) :
    let r := Real.sqrt ((1 - p) / (1 - q))
    (((1 + x) ^ p + (1 - x) ^ p) / 2) ^ (1 / p) ≤
      (((1 + r * x) ^ q + (1 - r * x) ^ q) / 2) ^ (1 / q) := by
  intro r
  set C : ℝ := (1 - p) * x ^ 2
  have hC : 0 < C := mul_pos (by linarith) (sq_pos_of_pos hx0)
  let y : ℝ → ℝ := fun s => Real.sqrt (C / (1 - s))
  let Z : ℝ → ℝ := fun s => ((1 + y s) ^ s + (1 - y s) ^ s) / 2
  let ψ : ℝ → ℝ := fun s => Real.log (Z s) / s
  have hy_bounds : ∀ s ∈ Set.Icc q p, 0 < y s ∧ y s < 1 := by
    intro s hs
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hpos : 0 < C / (1 - s) := div_pos hC hs1
    have hle : C / (1 - s) ≤ x ^ 2 := by
      rw [div_le_iff₀ hs1]
      dsimp [C]; nlinarith [hs.2, sq_nonneg x]
    refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
    calc y s ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt hle
      _ = x := Real.sqrt_sq hx0.le
      _ < 1 := hx1
  have hderiv : ∀ s ∈ Set.Icc q p,
      HasDerivAt ψ ((s * ((1 + y s) ^ s / ((1 + y s) ^ s + (1 - y s) ^ s) * Real.log (1 + y s) +
          (1 - (1 + y s) ^ s / ((1 + y s) ^ s + (1 - y s) ^ s)) * Real.log (1 - y s) +
          s * (-y s / (2 * (s - 1))) *
            ((1 + y s) ^ s / ((1 + y s) ^ s + (1 - y s) ^ s) / (1 + y s) -
             (1 - (1 + y s) ^ s / ((1 + y s) ^ s + (1 - y s) ^ s)) / (1 - y s))) -
          Real.log (Z s)) / s ^ 2) s := by
    intro s hs
    obtain ⟨hy0, hy1⟩ := hy_bounds s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have ha : 0 < 1 + y s := by linarith
    have hb : 0 < 1 - y s := by linarith
    have hysq : y s ^ 2 = C / (1 - s) := Real.sq_sqrt (div_nonneg hC.le hs1.le)
    have hdy : HasDerivAt y (-y s / (2 * (s - 1))) s := by
      have hdiv : HasDerivAt (fun t => C / (1 - t)) (C / (1 - s) ^ 2) s := by
        have h1 : HasDerivAt (fun t => 1 - t) (-1) s := (hasDerivAt_id s).const_sub (1 : ℝ)
        refine ((hasDerivAt_const s C).div h1 hs1.ne').congr_deriv ?_
        ring
      refine (hdiv.sqrt (div_pos hC hs1).ne').congr_deriv ?_
      have hys_ne : y s ≠ 0 := hy0.ne'
      have hs1' : s - 1 ≠ 0 := by linarith
      have hsq_eq : Real.sqrt (C / (1 - s)) = y s := rfl
      rw [hsq_eq]
      have hCeq : C = y s ^ 2 * (1 - s) := by rw [hysq, div_mul_cancel₀ _ hs1.ne']
      rw [hCeq]; field_simp [hs1.ne', hs1', hys_ne]; ring
    have hda : HasDerivAt (fun t => (1 + y t) ^ t)
        ((1 + y s) ^ s * (Real.log (1 + y s) + s * (-y s / (2 * (s - 1))) / (1 + y s))) s := by
      refine ((hdy.const_add (1 : ℝ)).rpow (hasDerivAt_id s) ha).congr_deriv ?_
      have h1 : (1 + y s) ^ (s - 1) = (1 + y s) ^ s / (1 + y s) := by
        rw [Real.rpow_sub ha, Real.rpow_one]
      simp only [id_eq]; rw [h1]; field_simp [ha.ne']; ring
    have hdb : HasDerivAt (fun t => (1 - y t) ^ t)
        ((1 - y s) ^ s * (Real.log (1 - y s) - s * (-y s / (2 * (s - 1))) / (1 - y s))) s := by
      refine ((hdy.const_sub (1 : ℝ)).rpow (hasDerivAt_id s) hb).congr_deriv ?_
      have h1 : (1 - y s) ^ (s - 1) = (1 - y s) ^ s / (1 - y s) := by
        rw [Real.rpow_sub hb, Real.rpow_one]
      simp only [id_eq]; rw [h1]; field_simp [hb.ne']; ring
    have hZpos : 0 < Z s := by
      dsimp [Z]; exact div_pos (add_pos (Real.rpow_pos_of_pos ha s) (Real.rpow_pos_of_pos hb s)) (by norm_num)
    have hdZ : HasDerivAt Z
        (((1 + y s) ^ s * (Real.log (1 + y s) + s * (-y s / (2 * (s - 1))) / (1 + y s)) +
          (1 - y s) ^ s * (Real.log (1 - y s) - s * (-y s / (2 * (s - 1))) / (1 - y s))) / 2) s :=
      (hda.add hdb).div_const 2
    have hdlogZ := hdZ.log hZpos.ne'
    refine (hdlogZ.div (hasDerivAt_id s) hs0.ne').congr_deriv ?_
    have hab : (1 + y s) ^ s + (1 - y s) ^ s ≠ 0 :=
      (add_pos (Real.rpow_pos_of_pos ha s) (Real.rpow_pos_of_pos hb s)).ne'
    simp only [id_eq]
    dsimp only [Z]
    field_simp [hs0.ne', hab, ha.ne', hb.ne']
    ring
  have hanti : AntitoneOn ψ (Set.Icc q p) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc q p)
    · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hderiv s hs').deriv]
      obtain ⟨hy0, hy1⟩ := hy_bounds s hs'
      have hnum := two_point_psi_deriv_nonpos (s := s) (y := y s)
        (by linarith [hs'.1]) (ne_of_lt (by linarith [hs'.2])) hy0 hy1
      exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg s)
  have hle := hanti (Set.left_mem_Icc.mpr hqp.le) (Set.right_mem_Icc.mpr hqp.le) hqp.le
  have hyp : y p = x := by
    dsimp [y, C]
    rw [mul_div_cancel_left₀ _ (by linarith : 1 - p ≠ 0), Real.sqrt_sq hx0.le]
  have hyq : y q = r * x := by
    dsimp [y, C, r]
    rw [show (1 - p) * x ^ 2 / (1 - q) = (1 - p) / (1 - q) * x ^ 2 by ring,
      Real.sqrt_mul (div_nonneg (by linarith) (by linarith)), Real.sqrt_sq hx0.le]
  have hZq_pos : 0 < ((1 + r * x) ^ q + (1 - r * x) ^ q) / 2 := by
    obtain ⟨hy0, hy1⟩ := hy_bounds q (Set.left_mem_Icc.mpr hqp.le)
    rw [hyq] at hy0 hy1
    exact div_pos (add_pos (Real.rpow_pos_of_pos (by linarith) q) (Real.rpow_pos_of_pos (by linarith) q)) (by norm_num)
  have hZp_pos : 0 < ((1 + x) ^ p + (1 - x) ^ p) / 2 :=
    div_pos (add_pos (Real.rpow_pos_of_pos (by linarith) p) (Real.rpow_pos_of_pos (by linarith) p)) (by norm_num)
  have hexp := Real.exp_le_exp.mpr hle
  dsimp [ψ, Z] at hexp
  rw [hyq, hyp] at hexp
  rw [Real.rpow_def_of_pos hZq_pos, Real.rpow_def_of_pos hZp_pos]
  simpa [div_eq_mul_inv] using hexp

/-- **2-point Forward Hypercontractive Inequality** (for all `1 < p ≤ q`, `0 ≤ r`,
`r² ≤ (p - 1)/(q - 1)`, and `u, v ≥ 0`):
`((((1+r)/2 u + (1-r)/2 v)^q + ((1-r)/2 u + (1+r)/2 v)^q) / 2) ≤ ((u^p + v^p) / 2)^{q/p}`. -/
theorem two_point_forward_hc {p q r u v : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (hr0 : 0 ≤ r) (hr : r ^ 2 ≤ (p - 1) / (q - 1)) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (((1 + r) / 2 * u + (1 - r) / 2 * v) ^ q + ((1 - r) / 2 * u + (1 + r) / 2 * v) ^ q) / 2 ≤
      ((u ^ p + v ^ p) / 2) ^ (q / p) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hqp0 : 0 < q / p := div_pos hq0 hp0
  have hr1 : r ≤ 1 := by
    have h1 : (p - 1) / (q - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  -- Step 1: prove the normalized version on `x ∈ [0, 1]`.
  have hnorm : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ((1 + r * x) ^ q + (1 - r * x) ^ q) / 2 ≤ (((1 + x) ^ p + (1 - x) ^ p) / 2) ^ (q / p) := by
    -- First for `x ∈ (0, 1)`:
    have hopen : ∀ x : ℝ, 0 < x → x < 1 →
        ((1 + r * x) ^ q + (1 - r * x) ^ q) / 2 ≤ (((1 + x) ^ p + (1 - x) ^ p) / 2) ^ (q / p) := by
      intro x hx0 hx1
      set rmax : ℝ := Real.sqrt ((p - 1) / (q - 1))
      have hrmax_ge : r ≤ rmax := by
        rw [← Real.sqrt_sq hr0]
        exact Real.sqrt_le_sqrt hr
      have hrmax_le1 : rmax ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt ((div_le_one (by linarith)).mpr (by linarith))
      have hmono_r : ((1 + r * x) ^ q + (1 - r * x) ^ q) / 2 ≤
          ((1 + rmax * x) ^ q + (1 - rmax * x) ^ q) / 2 :=
        even_rpow_monotoneOn (by linarith) ⟨by positivity, by nlinarith⟩
          ⟨by positivity, by nlinarith⟩ (by nlinarith)
      refine le_trans hmono_r ?_
      rcases eq_or_lt_of_le hpq with rfl | hlt
      · have hrm : rmax = 1 := by dsimp [rmax]; rw [div_self (by linarith), Real.sqrt_one]
        rw [hrm, one_mul, div_self hp0.ne', Real.rpow_one]
      · have hpsi := psi_forward_le hp hlt hx0 hx1
        have hbase_nn : 0 ≤ ((1 + rmax * x) ^ q + (1 - rmax * x) ^ q) / 2 := by
          apply div_nonneg (add_nonneg (Real.rpow_nonneg (by nlinarith) q)
            (Real.rpow_nonneg (by nlinarith) q)) (by norm_num)
        have hbase2_nn : 0 ≤ ((1 + x) ^ p + (1 - x) ^ p) / 2 := by
          apply div_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) p)
            (Real.rpow_nonneg (by linarith) p)) (by norm_num)
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hpsi hq0.le
        rw [← Real.rpow_mul hbase_nn, ← Real.rpow_mul hbase2_nn, one_div_mul_cancel hq0.ne',
          Real.rpow_one, one_div_mul_eq_div] at hpow
        exact hpow
    intro x hx0 hx1
    rcases eq_or_lt_of_le hx0 with rfl | hx0'
    · norm_num
    rcases eq_or_lt_of_le hx1 with rfl | hx1'
    · -- Continuity as `x → 1⁻` along `s_n = 1 - 1 / (n + 2)`
      let fL : ℝ → ℝ := fun t => ((1 + r * t) ^ q + (1 - r * t) ^ q) / 2
      let fR : ℝ → ℝ := fun t => (((1 + t) ^ p + (1 - t) ^ p) / 2) ^ (q / p)
      have hfL : Continuous fL :=
        (((continuous_const.add (continuous_const.mul continuous_id)).rpow_const fun _ => Or.inr hq0.le).add
          ((continuous_const.sub (continuous_const.mul continuous_id)).rpow_const fun _ => Or.inr hq0.le)).div_const 2
      have hfR : Continuous fR :=
        ((((continuous_const.add continuous_id).rpow_const fun _ => Or.inr hp0.le).add
          ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hp0.le)).div_const 2).rpow_const
            fun _ => Or.inr hqp0.le
      let seq : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
      have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
          refine h1.congr fun n => ?_
          push_cast; ring
        simpa [seq] using tendsto_const_nhds.sub h0
      have hle_seq : ∀ n : ℕ, fL (seq n) ≤ fR (seq n) := fun n =>
        hopen (seq n) (by dsimp [seq]; rw [sub_pos, div_lt_one (by positivity)]; linarith)
          (by dsimp [seq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])
      exact le_of_tendsto_of_tendsto (hfL.continuousAt.tendsto.comp hseq_lim)
        (hfR.continuousAt.tendsto.comp hseq_lim) (Filter.Eventually.of_forall hle_seq)
    · exact hopen x hx0' hx1'
  -- Step 2: reduce `(u, v)` to `x = |u - v| / (u + v) ∈ [0, 1]` by homogeneity.
  set m : ℝ := (u + v) / 2
  rcases eq_or_lt_of_le (show 0 ≤ m by dsimp [m]; linarith) with hm0 | hm_pos
  · have hu0 : u = 0 := by dsimp [m] at hm0; linarith
    have hv0 : v = 0 := by dsimp [m] at hm0; linarith
    subst hu0; subst hv0
    simp [Real.zero_rpow hq0.ne', Real.zero_rpow hp0.ne', Real.zero_rpow hqp0.ne']
  · have huv_ne : u + v ≠ 0 := by dsimp [m] at hm_pos; linarith
    set x : ℝ := |u - v| / (u + v)
    have hx0 : 0 ≤ x := div_nonneg (abs_nonneg _) (by dsimp [m] at hm_pos; linarith)
    have hx1 : x ≤ 1 := by
      rw [div_le_one (by dsimp [m] at hm_pos; linarith)]
      rw [abs_le]; constructor <;> linarith
    have hcase : (u = m * (1 + x) ∧ v = m * (1 - x)) ∨ (u = m * (1 - x) ∧ v = m * (1 + x)) := by
      rcases le_total v u with hvu | huv
      · left
        have hx' : x = (u - v) / (u + v) := by dsimp [x]; rw [abs_of_nonneg (by linarith)]
        rw [hx']; dsimp [m]; constructor <;> field_simp [huv_ne] <;> ring
      · right
        have hx' : x = (v - u) / (u + v) := by
          dsimp [x]; rw [abs_of_nonpos (by linarith)]; ring
        rw [hx']; dsimp [m]; constructor <;> field_simp [huv_ne] <;> ring
    have hscaled : (((1 + r) / 2 * u + (1 - r) / 2 * v) ^ q +
        ((1 - r) / 2 * u + (1 + r) / 2 * v) ^ q) / 2 =
        m ^ q * (((1 + r * x) ^ q + (1 - r * x) ^ q) / 2) ∧
        ((u ^ p + v ^ p) / 2) ^ (q / p) =
        m ^ q * ((((1 + x) ^ p + (1 - x) ^ p) / 2) ^ (q / p)) := by
      have hm_le : 0 ≤ m := hm_pos.le
      have h1rx : 0 ≤ 1 + r * x := by nlinarith
      have h2rx : 0 ≤ 1 - r * x := by nlinarith
      have h1x : 0 ≤ 1 + x := by linarith
      have h2x : 0 ≤ 1 - x := by linarith
      rcases hcase with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
      · rw [hu_eq, hv_eq]
        constructor
        · rw [show (1 + r) / 2 * (m * (1 + x)) + (1 - r) / 2 * (m * (1 - x)) = m * (1 + r * x) by ring,
            show (1 - r) / 2 * (m * (1 + x)) + (1 + r) / 2 * (m * (1 - x)) = m * (1 - r * x) by ring,
            Real.mul_rpow hm_le h1rx, Real.mul_rpow hm_le h2rx]
          ring
        · rw [Real.mul_rpow hm_le h1x, Real.mul_rpow hm_le h2x,
            show (m ^ p * (1 + x) ^ p + m ^ p * (1 - x) ^ p) / 2 =
              m ^ p * (((1 + x) ^ p + (1 - x) ^ p) / 2) by ring,
            Real.mul_rpow (Real.rpow_nonneg hm_le p)
              (div_nonneg (add_nonneg (Real.rpow_nonneg h1x p) (Real.rpow_nonneg h2x p)) (by norm_num)),
            ← Real.rpow_mul hm_le, mul_div_cancel₀ q hp0.ne']
      · rw [hu_eq, hv_eq]
        constructor
        · rw [show (1 + r) / 2 * (m * (1 - x)) + (1 - r) / 2 * (m * (1 + x)) = m * (1 - r * x) by ring,
            show (1 - r) / 2 * (m * (1 - x)) + (1 + r) / 2 * (m * (1 + x)) = m * (1 + r * x) by ring,
            Real.mul_rpow hm_le h1rx, Real.mul_rpow hm_le h2rx]
          ring
        · rw [Real.mul_rpow hm_le h1x, Real.mul_rpow hm_le h2x,
            show (m ^ p * (1 - x) ^ p + m ^ p * (1 + x) ^ p) / 2 =
              m ^ p * (((1 + x) ^ p + (1 - x) ^ p) / 2) by ring,
            Real.mul_rpow (Real.rpow_nonneg hm_le p)
              (div_nonneg (add_nonneg (Real.rpow_nonneg h1x p) (Real.rpow_nonneg h2x p)) (by norm_num)),
            ← Real.rpow_mul hm_le, mul_div_cancel₀ q hp0.ne']
    rw [hscaled.1, hscaled.2]
    exact mul_le_mul_of_nonneg_left (hnorm x hx0 hx1) (Real.rpow_nonneg hm_pos.le q)

/-- **2-point Reverse Hypercontractive Inequality** (Borell, for all `0 < q ≤ p < 1`, `0 ≤ r`,
`r² ≤ (1 - p)/(1 - q)`, and `u, v ≥ 0`):
`((u^p + v^p) / 2)^{q/p} ≤ (((1+r)/2 u + (1-r)/2 v)^q + ((1-r)/2 u + (1+r)/2 v)^q) / 2`. -/
theorem two_point_reverse_hc {q p r u v : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1)
    (hr0 : 0 ≤ r) (hr : r ^ 2 ≤ (1 - p) / (1 - q)) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((u ^ p + v ^ p) / 2) ^ (q / p) ≤
      (((1 + r) / 2 * u + (1 - r) / 2 * v) ^ q + ((1 - r) / 2 * u + (1 + r) / 2 * v) ^ q) / 2 := by
  have hp0 : 0 < p := by linarith
  have hqp0 : 0 < q / p := div_pos hq hp0
  have hr1 : r ≤ 1 := by
    have h1 : (1 - p) / (1 - q) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  have hnorm : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (((1 + x) ^ p + (1 - x) ^ p) / 2) ^ (q / p) ≤ ((1 + r * x) ^ q + (1 - r * x) ^ q) / 2 := by
    have hopen : ∀ x : ℝ, 0 < x → x < 1 →
        (((1 + x) ^ p + (1 - x) ^ p) / 2) ^ (q / p) ≤ ((1 + r * x) ^ q + (1 - r * x) ^ q) / 2 := by
      intro x hx0 hx1
      set rmax : ℝ := Real.sqrt ((1 - p) / (1 - q))
      have hrmax_ge : r ≤ rmax := by
        rw [← Real.sqrt_sq hr0]
        exact Real.sqrt_le_sqrt hr
      have hrmax_le1 : rmax ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt ((div_le_one (by linarith)).mpr (by linarith))
      have hanti_r : ((1 + rmax * x) ^ q + (1 - rmax * x) ^ q) / 2 ≤
          ((1 + r * x) ^ q + (1 - r * x) ^ q) / 2 :=
        even_rpow_antitoneOn hq (by linarith) ⟨by positivity, by nlinarith⟩
          ⟨by positivity, by nlinarith⟩ (by nlinarith)
      refine le_trans ?_ hanti_r
      rcases eq_or_lt_of_le hqp with rfl | hlt
      · have hrm : rmax = 1 := by dsimp [rmax]; rw [div_self (by linarith), Real.sqrt_one]
        rw [hrm, one_mul, div_self hq.ne', Real.rpow_one]
      · have hpsi := psi_reverse_ge hq hlt hp hx0 hx1
        have hbase_nn : 0 ≤ ((1 + rmax * x) ^ q + (1 - rmax * x) ^ q) / 2 := by
          apply div_nonneg (add_nonneg (Real.rpow_nonneg (by nlinarith) q)
            (Real.rpow_nonneg (by nlinarith) q)) (by norm_num)
        have hbase2_nn : 0 ≤ ((1 + x) ^ p + (1 - x) ^ p) / 2 := by
          apply div_nonneg (add_nonneg (Real.rpow_nonneg (by linarith) p)
            (Real.rpow_nonneg (by linarith) p)) (by norm_num)
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase2_nn _) hpsi hq.le
        rw [← Real.rpow_mul hbase_nn, ← Real.rpow_mul hbase2_nn, one_div_mul_cancel hq.ne',
          Real.rpow_one, one_div_mul_eq_div] at hpow
        exact hpow
    intro x hx0 hx1
    rcases eq_or_lt_of_le hx0 with rfl | hx0'
    · norm_num
    rcases eq_or_lt_of_le hx1 with rfl | hx1'
    · let fL : ℝ → ℝ := fun t => (((1 + t) ^ p + (1 - t) ^ p) / 2) ^ (q / p)
      let fR : ℝ → ℝ := fun t => ((1 + r * t) ^ q + (1 - r * t) ^ q) / 2
      have hfL : Continuous fL :=
        ((((continuous_const.add continuous_id).rpow_const fun _ => Or.inr hp0.le).add
          ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hp0.le)).div_const 2).rpow_const
            fun _ => Or.inr hqp0.le
      have hfR : Continuous fR :=
        (((continuous_const.add (continuous_const.mul continuous_id)).rpow_const fun _ => Or.inr hq.le).add
          ((continuous_const.sub (continuous_const.mul continuous_id)).rpow_const fun _ => Or.inr hq.le)).div_const 2
      let seq : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
      have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
          refine h1.congr fun n => ?_
          push_cast; ring
        simpa [seq] using tendsto_const_nhds.sub h0
      have hle_seq : ∀ n : ℕ, fL (seq n) ≤ fR (seq n) := fun n =>
        hopen (seq n) (by dsimp [seq]; rw [sub_pos, div_lt_one (by positivity)]; linarith)
          (by dsimp [seq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])
      exact le_of_tendsto_of_tendsto (hfL.continuousAt.tendsto.comp hseq_lim)
        (hfR.continuousAt.tendsto.comp hseq_lim) (Filter.Eventually.of_forall hle_seq)
    · exact hopen x hx0' hx1'
  set m : ℝ := (u + v) / 2
  rcases eq_or_lt_of_le (show 0 ≤ m by dsimp [m]; linarith) with hm0 | hm_pos
  · have hu0 : u = 0 := by dsimp [m] at hm0; linarith
    have hv0 : v = 0 := by dsimp [m] at hm0; linarith
    subst hu0; subst hv0
    simp [Real.zero_rpow hq.ne', Real.zero_rpow hp0.ne', Real.zero_rpow hqp0.ne']
  · have huv_ne : u + v ≠ 0 := by dsimp [m] at hm_pos; linarith
    set x : ℝ := |u - v| / (u + v)
    have hx0 : 0 ≤ x := div_nonneg (abs_nonneg _) (by dsimp [m] at hm_pos; linarith)
    have hx1 : x ≤ 1 := by
      rw [div_le_one (by dsimp [m] at hm_pos; linarith)]
      rw [abs_le]; constructor <;> linarith
    have hcase : (u = m * (1 + x) ∧ v = m * (1 - x)) ∨ (u = m * (1 - x) ∧ v = m * (1 + x)) := by
      rcases le_total v u with hvu | huv
      · left
        have hx' : x = (u - v) / (u + v) := by dsimp [x]; rw [abs_of_nonneg (by linarith)]
        rw [hx']; dsimp [m]; constructor <;> field_simp [huv_ne] <;> ring
      · right
        have hx' : x = (v - u) / (u + v) := by
          dsimp [x]; rw [abs_of_nonpos (by linarith)]; ring
        rw [hx']; dsimp [m]; constructor <;> field_simp [huv_ne] <;> ring
    have hscaled : (((1 + r) / 2 * u + (1 - r) / 2 * v) ^ q +
        ((1 - r) / 2 * u + (1 + r) / 2 * v) ^ q) / 2 =
        m ^ q * (((1 + r * x) ^ q + (1 - r * x) ^ q) / 2) ∧
        ((u ^ p + v ^ p) / 2) ^ (q / p) =
        m ^ q * ((((1 + x) ^ p + (1 - x) ^ p) / 2) ^ (q / p)) := by
      have hm_le : 0 ≤ m := hm_pos.le
      have h1rx : 0 ≤ 1 + r * x := by nlinarith
      have h2rx : 0 ≤ 1 - r * x := by nlinarith
      have h1x : 0 ≤ 1 + x := by linarith
      have h2x : 0 ≤ 1 - x := by linarith
      rcases hcase with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
      · rw [hu_eq, hv_eq]
        constructor
        · rw [show (1 + r) / 2 * (m * (1 + x)) + (1 - r) / 2 * (m * (1 - x)) = m * (1 + r * x) by ring,
            show (1 - r) / 2 * (m * (1 + x)) + (1 + r) / 2 * (m * (1 - x)) = m * (1 - r * x) by ring,
            Real.mul_rpow hm_le h1rx, Real.mul_rpow hm_le h2rx]
          ring
        · rw [Real.mul_rpow hm_le h1x, Real.mul_rpow hm_le h2x,
            show (m ^ p * (1 + x) ^ p + m ^ p * (1 - x) ^ p) / 2 =
              m ^ p * (((1 + x) ^ p + (1 - x) ^ p) / 2) by ring,
            Real.mul_rpow (Real.rpow_nonneg hm_le p)
              (div_nonneg (add_nonneg (Real.rpow_nonneg h1x p) (Real.rpow_nonneg h2x p)) (by norm_num)),
            ← Real.rpow_mul hm_le, mul_div_cancel₀ q hp0.ne']
      · rw [hu_eq, hv_eq]
        constructor
        · rw [show (1 + r) / 2 * (m * (1 - x)) + (1 - r) / 2 * (m * (1 + x)) = m * (1 - r * x) by ring,
            show (1 - r) / 2 * (m * (1 - x)) + (1 + r) / 2 * (m * (1 + x)) = m * (1 + r * x) by ring,
            Real.mul_rpow hm_le h1rx, Real.mul_rpow hm_le h2rx]
          ring
        · rw [Real.mul_rpow hm_le h1x, Real.mul_rpow hm_le h2x,
            show (m ^ p * (1 - x) ^ p + m ^ p * (1 + x) ^ p) / 2 =
              m ^ p * (((1 + x) ^ p + (1 - x) ^ p) / 2) by ring,
            Real.mul_rpow (Real.rpow_nonneg hm_le p)
              (div_nonneg (add_nonneg (Real.rpow_nonneg h1x p) (Real.rpow_nonneg h2x p)) (by norm_num)),
            ← Real.rpow_mul hm_le, mul_div_cancel₀ q hp0.ne']
    rw [hscaled.1, hscaled.2]
    exact mul_le_mul_of_nonneg_left (hnorm x hx0 hx1) (Real.rpow_nonneg hm_pos.le q)

end TwoPointCalculus

/-! ## Part 4: `L^s` Minkowski (`s ≥ 1`) and General Forward Hypercontractivity -/

section ForwardHC

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Nonnegativity preservation of `T_r` for `|r| ≤ 1`. -/
lemma T_nonneg {r : ℝ} (hr : |r| ≤ 1) {h : (α → Bool) → ℝ} (hh : ∀ x, 0 ≤ h x) (x : α → Bool) :
    0 ≤ T r h x := by
  unfold T
  apply Finset.sum_nonneg
  intro y _
  apply mul_nonneg _ (hh y)
  apply Finset.prod_nonneg
  intro i _
  have := abs_le.mp hr
  unfold kfac
  split_ifs <;> linarith

/-- `T_r h` on `Option α` expressed as a convex combination of `T_r h_+` and `T_r h_-`. -/
lemma T_option_split (r : ℝ) (h : (Option α → Bool) → ℝ) (c : Bool) (x : α → Bool) :
    T r h (QStab.HC.ocons c x) =
      (if c then (1 + r) / 2 else (1 - r) / 2) * T r (fun y => h (QStab.HC.ocons true y)) x +
      (if c then (1 - r) / 2 else (1 + r) / 2) * T r (fun y => h (QStab.HC.ocons false y)) x := by
  rw [QStab.HC.T_option]
  have hadd : T r (fun y => (h (QStab.HC.ocons true y) + h (QStab.HC.ocons false y)) / 2) x =
      (T r (fun y => h (QStab.HC.ocons true y)) x + T r (fun y => h (QStab.HC.ocons false y)) x) / 2 := by
    rw [show (fun y => (h (QStab.HC.ocons true y) + h (QStab.HC.ocons false y)) / 2) =
      (fun y => (1 / 2 : ℝ) * (h (QStab.HC.ocons true y) + h (QStab.HC.ocons false y))) from
      funext fun y => by ring, T_smul, T_add]
    ring
  have hsub : T r (fun y => (h (QStab.HC.ocons true y) - h (QStab.HC.ocons false y)) / 2) x =
      (T r (fun y => h (QStab.HC.ocons true y)) x - T r (fun y => h (QStab.HC.ocons false y)) x) / 2 := by
    rw [show (fun y => (h (QStab.HC.ocons true y) - h (QStab.HC.ocons false y)) / 2) =
      (fun y => (1 / 2 : ℝ) * (h (QStab.HC.ocons true y) + (-1 : ℝ) * h (QStab.HC.ocons false y))) from
      funext fun y => by ring, T_smul, T_add, T_smul]
    ring
  rw [hadd, hsub]
  cases c <;> simp [sgn] <;> ring

/-- Minkowski's inequality in `L^s` for `s ≥ 1` and nonnegative `F, G`:
`E[(F + G)^s] ≤ ((E[F^s])^{1/s} + (E[G^s])^{1/s})^s`. -/
lemma E_add_rpow_le {s : ℝ} (hs : 1 ≤ s) {F G : (α → Bool) → ℝ}
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x) :
    E (fun x => (F x + G x) ^ s) ≤
      (E (fun x => F x ^ s) ^ (1 / s) + E (fun x => G x ^ s) ^ (1 / s)) ^ s := by
  have hs0 : 0 < s := by linarith
  set A : ℝ := E (fun x => F x ^ s) ^ (1 / s)
  set B : ℝ := E (fun x => G x ^ s) ^ (1 / s)
  have hFs_nn : 0 ≤ E (fun x => F x ^ s) := QStab.HC.E_nonneg_of fun x => Real.rpow_nonneg (hF x) s
  have hGs_nn : 0 ≤ E (fun x => G x ^ s) := QStab.HC.E_nonneg_of fun x => Real.rpow_nonneg (hG x) s
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hFs_nn _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hGs_nn _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hFs0 : E (fun x => F x ^ s) = 0 := by
      have : A ^ s = E (fun x => F x ^ s) := by
        dsimp [A]; rw [← Real.rpow_mul hFs_nn, one_div_mul_cancel hs0.ne', Real.rpow_one]
      rw [← hA0, Real.zero_rpow hs0.ne'] at this; exact this.symm
    have hFz : ∀ x, F x = 0 := fun x => by
      have := QStab.HC.eq_zero_of_E_nonpos (f := fun x => F x ^ s)
        (fun x => Real.rpow_nonneg (hF x) s) hFs0.le x
      by_contra hne
      have := Real.rpow_pos_of_pos (lt_of_le_of_ne (hF x) (Ne.symm hne)) s
      linarith
    simp only [hFz, zero_add, ← hA0]
    dsimp [B]
    rw [← Real.rpow_mul hGs_nn, one_div_mul_cancel hs0.ne', Real.rpow_one]
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · have hGs0 : E (fun x => G x ^ s) = 0 := by
      have : B ^ s = E (fun x => G x ^ s) := by
        dsimp [B]; rw [← Real.rpow_mul hGs_nn, one_div_mul_cancel hs0.ne', Real.rpow_one]
      rw [← hB0, Real.zero_rpow hs0.ne'] at this; exact this.symm
    have hGz : ∀ x, G x = 0 := fun x => by
      have := QStab.HC.eq_zero_of_E_nonpos (f := fun x => G x ^ s)
        (fun x => Real.rpow_nonneg (hG x) s) hGs0.le x
      by_contra hne
      have := Real.rpow_pos_of_pos (lt_of_le_of_ne (hG x) (Ne.symm hne)) s
      linarith
    simp only [hGz, add_zero, ← hB0]
    dsimp [A]
    rw [← Real.rpow_mul hFs_nn, one_div_mul_cancel hs0.ne', Real.rpow_one]
  -- Main case: `A > 0` and `B > 0`.
  have hAB : 0 < A + B := add_pos hA_pos hB_pos
  have hconv := convexOn_rpow hs
  have hpt : ∀ x, ((F x + G x) / (A + B)) ^ s ≤
      (A / (A + B)) * (F x / A) ^ s + (B / (A + B)) * (G x / B) ^ s := by
    intro x
    have hcomb : (F x + G x) / (A + B) = (A / (A + B)) * (F x / A) + (B / (A + B)) * (G x / B) := by
      field_simp [hA_pos.ne', hB_pos.ne', hAB.ne']
    rw [hcomb]
    have hc := hconv.2 (div_nonneg (hF x) hA_pos.le) (div_nonneg (hG x) hB_pos.le)
      (div_nonneg hA_pos.le hAB.le) (div_nonneg hB_pos.le hAB.le)
      (by field_simp [hAB.ne'])
    simpa [smul_eq_mul] using hc
  have hE := E_mono hpt
  rw [E_add, E_smul, E_smul] at hE
  have hE1 : E (fun x => (F x / A) ^ s) = 1 := by
    have : (fun x => (F x / A) ^ s) = fun x => A ^ (-s) * F x ^ s := by
      funext x
      rw [Real.div_rpow (hF x) hA_pos.le, div_eq_inv_mul, Real.rpow_neg hA_pos.le]
    rw [this, E_smul]
    have hAs : A ^ s = E (fun x => F x ^ s) := by
      dsimp [A]; rw [← Real.rpow_mul hFs_nn, one_div_mul_cancel hs0.ne', Real.rpow_one]
    rw [← hAs, Real.rpow_neg hA_pos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hA_pos s).ne']
  have hE2 : E (fun x => (G x / B) ^ s) = 1 := by
    have : (fun x => (G x / B) ^ s) = fun x => B ^ (-s) * G x ^ s := by
      funext x
      rw [Real.div_rpow (hG x) hB_pos.le, div_eq_inv_mul, Real.rpow_neg hB_pos.le]
    rw [this, E_smul]
    have hBs : B ^ s = E (fun x => G x ^ s) := by
      dsimp [B]; rw [← Real.rpow_mul hGs_nn, one_div_mul_cancel hs0.ne', Real.rpow_one]
    rw [← hBs, Real.rpow_neg hB_pos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hB_pos s).ne']
  rw [hE1, hE2, mul_one, mul_one, show A / (A + B) + B / (A + B) = 1 by field_simp [hAB.ne']] at hE
  have hscale : E (fun x => ((F x + G x) / (A + B)) ^ s) =
      E (fun x => (F x + G x) ^ s) / (A + B) ^ s := by
    have : (fun x => ((F x + G x) / (A + B)) ^ s) = fun x => ((A + B) ^ s)⁻¹ * (F x + G x) ^ s := by
      funext x; rw [Real.div_rpow (add_nonneg (hF x) (hG x)) hAB.le, div_eq_inv_mul]
    rw [this, E_smul, div_eq_inv_mul]
  rw [hscale, div_le_one (Real.rpow_pos_of_pos hAB s)] at hE
  exact hE

/-- **General Forward Hypercontractivity (`p → q`)** for nonnegative functions on any finite cube:
if `1 < p ≤ q`, `0 ≤ r`, `r² ≤ (p - 1)/(q - 1)`, and `h ≥ 0`, then
`E[(T_r h)^q] ≤ (E[h^p])^{q/p}`. -/
theorem forward_hc_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p q r : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (hr0 : 0 ≤ r) (hr : r ^ 2 ≤ (p - 1) / (q - 1))
    {h : (ι → Bool) → ℝ} (hh : ∀ x, 0 ≤ h x) :
    E (fun x => T r h x ^ q) ≤ E (fun x => h x ^ p) ^ (q / p) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr1 : r ≤ 1 := by
    have h1 : (p - 1) / (q - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  have habs_r : |r| ≤ 1 := abs_le.mpr ⟨by linarith, hr1⟩
  suffices ∀ (h : (ι → Bool) → ℝ), (∀ x, 0 ≤ h x) →
      E (fun x => T r h x ^ q) ≤ E (fun x => h x ^ p) ^ (q / p) from this h hh
  refine QStab.HC.cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ (h : (α → Bool) → ℝ), (∀ x, 0 ≤ h x) →
      E (fun x => T r h x ^ q) ≤ E (fun x => h x ^ p) ^ (q / p)) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα h hh
    have h1 := hα (fun y => h (y ∘ e.symm)) (fun y => hh _)
    rw [show (fun x => T r (fun y => h (y ∘ e.symm)) x ^ q) = (fun x => T r h (x ∘ e.symm) ^ q)
      from funext fun x => by rw [QStab.HC.T_comp_equiv e r h x]] at h1
    rwa [QStab.HC.E_comp_equiv e (fun z => T r h z ^ q),
      QStab.HC.E_comp_equiv e (fun z => h z ^ p)] at h1
  · intro α _ _ _ h hh
    rw [QStab.HC.E_of_isEmpty _ (fun _ => true), QStab.HC.E_of_isEmpty _ (fun _ => true),
      QStab.HC.T_of_isEmpty, ← Real.rpow_mul (hh _), mul_div_cancel₀ q hp0.ne']
  · intro α _ _ ih h hh
    set hT : (α → Bool) → ℝ := fun y => h (QStab.HC.ocons true y)
    set hF : (α → Bool) → ℝ := fun y => h (QStab.HC.ocons false y)
    have hhT : ∀ y, 0 ≤ hT y := fun y => hh _
    have hhF : ∀ y, 0 ≤ hF y := fun y => hh _
    have hTrT : ∀ y, 0 ≤ T r hT y := fun y => T_nonneg habs_r hhT y
    have hTrF : ∀ y, 0 ≤ T r hF y := fun y => T_nonneg habs_r hhF y
    have hE_lhs : E (fun x => T r h x ^ q) =
        E (fun y => (((1 + r) / 2 * T r hT y + (1 - r) / 2 * T r hF y) ^ q +
                     ((1 - r) / 2 * T r hT y + (1 + r) / 2 * T r hF y) ^ q) / 2) := by
      rw [QStab.HC.E_option, QStab.HC.E_half_add]
      congr 1; funext y
      simp only [T_option_split, if_true, Bool.false_eq_true, if_false]; rfl
    have hE_rhs : E (fun x => h x ^ p) = (E (fun y => hT y ^ p) + E (fun y => hF y ^ p)) / 2 := by
      rw [QStab.HC.E_option]
    rw [hE_lhs, hE_rhs]
    have hstep1 : E (fun y => (((1 + r) / 2 * T r hT y + (1 - r) / 2 * T r hF y) ^ q +
                               ((1 - r) / 2 * T r hT y + (1 + r) / 2 * T r hF y) ^ q) / 2) ≤
        E (fun y => ((T r hT y ^ p + T r hF y ^ p) / 2) ^ (q / p)) :=
      E_mono fun y => two_point_forward_hc hp hpq hr0 hr (hTrT y) (hTrF y)
    have hs1 : 1 ≤ q / p := (one_le_div hp0).mpr hpq
    have hmink := E_add_rpow_le (s := q / p) hs1
      (F := fun y => T r hT y ^ p / 2) (G := fun y => T r hF y ^ p / 2)
      (fun y => div_nonneg (Real.rpow_nonneg (hTrT y) p) (by norm_num))
      (fun y => div_nonneg (Real.rpow_nonneg (hTrF y) p) (by norm_num))
    have hsum_eq : (fun y => (T r hT y ^ p / 2 + T r hF y ^ p / 2) ^ (q / p)) =
        fun y => ((T r hT y ^ p + T r hF y ^ p) / 2) ^ (q / p) := by
      funext y; rw [← add_div]
    rw [hsum_eq] at hmink
    have hsimp_term : ∀ g : (α → Bool) → ℝ, (∀ y, 0 ≤ g y) →
        E (fun y => (T r g y ^ p / 2) ^ (q / p)) ^ (1 / (q / p)) ≤ E (fun y => g y ^ p) / 2 := by
      intro g hg
      have hTg : ∀ y, 0 ≤ T r g y := fun y => T_nonneg habs_r hg y
      have hrew : (fun y => (T r g y ^ p / 2) ^ (q / p)) =
          fun y => (1 / 2 : ℝ) ^ (q / p) * T r g y ^ q := by
        funext y
        rw [div_eq_mul_inv, mul_comm, ← one_div, Real.mul_rpow (by norm_num) (Real.rpow_nonneg (hTg y) p),
          ← Real.rpow_mul (hTg y), mul_div_cancel₀ q hp0.ne']
      rw [hrew, E_smul, Real.mul_rpow (Real.rpow_nonneg (by norm_num) _)
        (QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hTg y) q),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        mul_one_div_cancel (div_pos hq0 hp0).ne', Real.rpow_one]
      have hih := ih g hg
      have hqp_inv : 0 ≤ 1 / (q / p) := by positivity
      have hpow := Real.rpow_le_rpow
        (QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hTg y) q) hih hqp_inv
      rw [← Real.rpow_mul (QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hg y) p),
        mul_one_div_cancel (div_pos hq0 hp0).ne', Real.rpow_one] at hpow
      linarith
    have hT_bd := hsimp_term hT hhT
    have hF_bd := hsimp_term hF hhF
    have hinner_nn : 0 ≤ E (fun y => (T r hT y ^ p / 2) ^ (q / p)) ^ (1 / (q / p)) +
        E (fun y => (T r hF y ^ p / 2) ^ (q / p)) ^ (1 / (q / p)) :=
      add_nonneg
        (Real.rpow_nonneg (QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg (hTrT y) p) (by norm_num)) _) _)
        (Real.rpow_nonneg (QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg (hTrF y) p) (by norm_num)) _) _)
    calc _ ≤ E (fun y => ((T r hT y ^ p + T r hF y ^ p) / 2) ^ (q / p)) := hstep1
      _ ≤ (E (fun y => (T r hT y ^ p / 2) ^ (q / p)) ^ (1 / (q / p)) +
           E (fun y => (T r hF y ^ p / 2) ^ (q / p)) ^ (1 / (q / p))) ^ (q / p) := hmink
      _ ≤ ((E (fun y => hT y ^ p) + E (fun y => hF y ^ p)) / 2) ^ (q / p) := by
          apply Real.rpow_le_rpow hinner_nn _ (by positivity)
          linarith

/-- **General Indicator Forward Hypercontractivity** (Section 5.3, Rows 40–49 & 103–114):
for any `{0, 1}`-valued indicator `h` with mean `μ = E[h]`, any real `q ≥ 1` (e.g. `k ∈ {2,3,4,6,8}`),
and `r ∈ [0, 1]`,
`E[(T_r h)^q] ≤ (E h)^{q / (1 + (q - 1) r^2)}`. -/
theorem forward_hc_indicator_rpow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q r : ℝ} (hq : 1 ≤ q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {h : (ι → Bool) → ℝ} (hh : ∀ x, h x = 0 ∨ h x = 1) :
    E (fun x => T r h x ^ q) ≤ E h ^ (q / (1 + (q - 1) * r ^ 2)) := by
  have hh0 : ∀ x, 0 ≤ h x := fun x => by rcases hh x with h0 | h1 <;> linarith
  have hE0 : 0 ≤ E h := QStab.HC.E_nonneg_of hh0
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp [Real.rpow_one, E_T]
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · -- At `r = 0`, `T_0 h = const (E h)`.
    have hT0 : ∀ x, T 0 h x = E h := by
      intro x
      rw [T_eq_sum_fc]
      have honly : ∀ S : Finset ι, S ≠ ∅ → (0 : ℝ) ^ S.card * fc h S * chi S x = 0 := by
        intro S hS
        rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))]; ring
      rw [Finset.sum_eq_single ∅ (fun S _ hS => honly S hS) (by simp)]
      simp [fc_empty, chi_empty]
    simp only [hT0, E_const, sq, mul_zero, add_zero, div_one, le_refl]
  · set p : ℝ := 1 + (q - 1) * r ^ 2
    have hr2_le : r ^ 2 ≤ 1 := by nlinarith
    have hp : 1 < p := by dsimp [p]; nlinarith [sq_pos_of_pos hr_pos]
    have hpq : p ≤ q := by dsimp [p]; nlinarith
    have hr_eq : r ^ 2 ≤ (p - 1) / (q - 1) := by
      dsimp [p]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (by linarith)]
    have hhc := forward_hc_nonneg hp hpq hr0 hr_eq hh0
    have hpow : (fun x => h x ^ p) = h := by
      funext x
      rcases hh x with h0 | h1
      · rw [h0, Real.zero_rpow (by linarith)]
      · rw [h1, Real.one_rpow]
    rwa [hpow] at hhc

/-- Natural-power specialization (`k ≥ 2`, e.g. `k ∈ {2, 3, 4, 6, 8}`) with upper-anchor monotonicity
`0 ≤ r ≤ r₀ ≤ 1`: `E[(T_r h)^k] ≤ (E h)^{k / (1 + (k - 1) r₀^2)}`. -/
theorem forward_hc_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 2 ≤ k) {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1)
    {h : (ι → Bool) → ℝ} (hh : ∀ x, h x = 0 ∨ h x = 1) :
    E (fun x => T r h x ^ k) ≤ E h ^ ((k : ℝ) / (1 + ((k : ℝ) - 1) * r₀ ^ 2)) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have h1 := forward_hc_indicator_rpow hk1 hr0 (le_trans hrr₀ hr₀1) hh
  have hcast : (fun x => T r h x ^ (k : ℝ)) = fun x => T r h x ^ k := by
    funext x; exact Real.rpow_natCast _ k
  rw [hcast] at h1
  refine le_trans h1 ?_
  have hh0 : ∀ x, 0 ≤ h x := fun x => by rcases hh x with h0 | h1 <;> linarith
  have hh1 : ∀ x, h x ≤ 1 := fun x => by rcases hh x with h0 | h1 <;> linarith
  have hE0 : 0 ≤ E h := QStab.HC.E_nonneg_of hh0
  have hE1 : E h ≤ 1 := by simpa [E_const] using E_mono (g := fun _ => (1 : ℝ)) hh1
  have hr_sq : r ^ 2 ≤ r₀ ^ 2 := by nlinarith
  have hexp_le : (k : ℝ) / (1 + ((k : ℝ) - 1) * r₀ ^ 2) ≤ (k : ℝ) / (1 + ((k : ℝ) - 1) * r ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by nlinarith)
    nlinarith
  rcases eq_or_lt_of_le hE0 with hEz | hEp
  · rw [← hEz, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
  · exact Real.rpow_le_rpow_of_exponent_ge hEp hE1 hexp_le

/-- Convex secant linearization of `μ ↦ μ^e` for `e ≥ 1` on `[μ_lo, μ_hi] ⊆ [0, ∞)`:
if `L ≤ μ_lo^e`? No, for UPPER secant: if `μ_lo ≤ μ ≤ μ_hi` and `μ_lo^e ≤ u_lo`, `μ_hi^e ≤ u_hi`,
then `μ^e ≤ u_lo + ((u_hi - u_lo) / (μ_hi - μ_lo)) * (μ - μ_lo)` (and `μ^e ≤ u_lo` when `μ_lo = μ_hi`). -/
theorem rpow_le_upper_secant {e μ_lo μ_hi μ u_lo u_hi : ℝ} (he : 1 ≤ e)
    (h0 : 0 ≤ μ_lo) (hlo : μ_lo ≤ μ) (hhi : μ ≤ μ_hi)
    (hu_lo : μ_lo ^ e ≤ u_lo) (hu_hi : μ_hi ^ e ≤ u_hi) :
    μ ^ e ≤ if μ_lo = μ_hi then u_lo else
      u_lo + (u_hi - u_lo) / (μ_hi - μ_lo) * (μ - μ_lo) := by
  split_ifs with heq
  · have : μ = μ_lo := by linarith
    rwa [this]
  · have hlt : μ_lo < μ_hi := lt_of_le_of_ne (le_trans hlo hhi) heq
    set t : ℝ := (μ - μ_lo) / (μ_hi - μ_lo)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hμ : μ = (1 - t) * μ_lo + t * μ_hi := by
      dsimp [t]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
    have hconv := (convexOn_rpow he).2 h0 (le_trans h0 (le_trans hlo hhi))
      (sub_nonneg.mpr ht1) ht0 (by ring)
    rw [smul_eq_mul, smul_eq_mul, ← hμ] at hconv
    calc μ ^ e ≤ (1 - t) * μ_lo ^ e + t * μ_hi ^ e := hconv
      _ ≤ (1 - t) * u_lo + t * u_hi := by gcongr
      _ = u_lo + (u_hi - u_lo) / (μ_hi - μ_lo) * (μ - μ_lo) := by dsimp [t]; ring

end ForwardHC

end YuQ9.HC


