-- Prove2me | Definitions.hex_07.hex_3a.Def_YuHalf_Spec
-- name    : YuHalf_Spec
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-12T08:05:04.984859+00:00
-- url     : https://prove2.me/theorems/073ab669-4b39-56bf-8ae3-a03fe6dee174

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# YuHalf: Specification (Trusted Statement File)

Standalone formal statements of **Yu's half-order (`q = 1/2`) symmetric noise-stability conjecture**
across the entire correlation interval `ρ ∈ [-1, 1]`, for all finite dimensions `N ≥ 0` and for both
balanced Boolean (`{-1, 1}`-valued) and balanced bounded (`[-1, 1]`-valued) functions on the discrete
cube `{-1, 1}^N`, together with complete equality-case characterizations:

* **High-correlation regime (`9/10 ≤ |ρ| ≤ 1`):** Theorem 1.1 of Adel Javanmard and Vahab Mirrokni,
  *"A Self-Contained Proof of Yu's Symmetric `q = 1/2` Conjecture on `ρ ∈ [0.90, 1]` via Geometric-Mean
  Induction and Cauchy–Schwarz Duality"*, lifted to `ρ ∈ [-1, -9/10] ∪ [9/10, 1]` by sign reflection and
  to balanced bounded inputs `f : {-1, 1}^N → [-1, 1]` by convex-hull extremality.
* **Full correlation range (`|ρ| ≤ 1`):** Combining the `[9/10, 1]` theorem above with the small- and
  moderate-correlation theorem up to `R_old ≈ 0.9705814 > 9/10` (`QStab`, Theorem `half`) closes Yu's
  `q = 1/2` conjecture unconditionally across all `ρ ∈ [-1, 1]` with overlap `[9/10, R_old]`.

This file imports only Mathlib modules and contains only plain definitions, `Prop` statements of the
headlines, and self-contained sanity `example`s. Every headline theorem proved in `YuHalf/Headline.lean`
has a type that is literally one of the `Prop` definitions below.

## The Model

* A point of the cube `{-1, 1}^N` is `x : Fin N → Bool`, with `true` read as `+1` and `false` as `-1`;
  every dimension `N ≥ 0` is included.
* The uniform expectation is `expect f = 2^{-N} Σ_x f(x)`.
* `f` is *balanced* if `Σ_x f(x) = 0` (equivalently `expect f = 0`), *Boolean* if `f(x) ∈ {1, -1}` for
  all `x`, and *bounded* if `|f(x)| ≤ 1` for all `x`. (Writing `g = (1 + f)/2` identifies `{-1, 1}`-valued
  balanced `f` with `{0, 1}`-valued functions satisfying `E[g] = 1/2`, and `[-1, 1]`-valued balanced `f`
  with `[0, 1]`-valued functions satisfying `E[g] = 1/2`.)
* `f` is a *dictator* (including anti-dictators) if `f = x_i` or `f = -x_i` for some coordinate `i : Fin N`.
* `noiseOp ρ f` is the Bonami–Beckner noise operator `T_ρ f`, defined directly via its product transition
  kernel: each coordinate agrees independently with weight `(1 + ρ)/2` and flips with weight `(1 - ρ)/2`.
* `D(t) = √(1 + √(1 - t²))`. For `t ∈ [-1, 1]`, squaring confirms `D(t) = √((1 + t)/2) + √((1 - t)/2)`, so
  `expect (fun x => D (noiseOp ρ f x)) = E[√(T_ρ g) + √(1 - T_ρ g)]` and
  `D(|ρ|) = √((1 + |ρ|)/2) + √((1 - |ρ|)/2) = √((1 + ρ)/2) + √((1 - ρ)/2)`.
* The half-order deficit is `deficit ρ f = E[D(T_ρ f)] - D(|ρ|)`.
-/

namespace YuHalf.Spec

/-! ## The Cube, Uniform Expectation, and Function Classes -/

/-- The uniform average `E f = 2^{-N} Σ_{x ∈ {-1,1}^N} f(x)` of a real function on the discrete cube. -/
noncomputable def expect {N : ℕ} (f : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / 2 ^ N

/-- `f` is balanced: `E f = 0`, i.e. `Σ_x f(x) = 0`. -/
def IsBalanced {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∑ x, f x = 0

/-- `f` is Boolean: every value of `f` is `1` or `-1`. -/
def IsBoolean {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1

/-- `f` is bounded: every value of `f` lies in `[-1, 1]`. -/
def IsBounded {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∀ x, |f x| ≤ 1

/-- `f` is a dictator (or anti-dictator): `f = x_i` or `f = -x_i` for some coordinate `i : Fin N`,
where `x_i = 1` if `x i = true` and `x_i = -1` if `x i = false`. -/
def IsDictator {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∃ i : Fin N, (∀ x, f x = if x i then 1 else -1) ∨ (∀ x, f x = if x i then -1 else 1)

/-! ## The Bonami–Beckner Noise Operator -/

/-- The Bonami–Beckner noise kernel `∏_i k_ρ(x_i, y_i)`, where `k_ρ(a, b) = (1 + ρ)/2` if `a = b` and
`(1 - ρ)/2` otherwise. For `ρ ∈ [-1, 1]` this is the probability that a `ρ`-correlated copy of `x` equals `y`. -/
noncomputable def noiseKernel {N : ℕ} (ρ : ℝ) (x y : Fin N → Bool) : ℝ :=
  ∏ i, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2

/-- The Bonami–Beckner noise operator `(T_ρ f)(x) = Σ_y noiseKernel ρ x y · f(y)`. -/
noncomputable def noiseOp {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  ∑ y, noiseKernel ρ x y * f y

/-! ## The Half-Order Functional and Deficit -/

/-- `D(t) = √(1 + √(1 - t²))`. For `|t| ≤ 1` this equals `√((1 + t)/2) + √((1 - t)/2)`.
(`Real.sqrt` of a negative number is `0`; in every headline below, the hypotheses guarantee that both
`noiseOp ρ f x` and `|ρ|` lie in `[-1, 1]`.) -/
noncomputable def D (t : ℝ) : ℝ :=
  Real.sqrt (1 + Real.sqrt (1 - t ^ 2))

/-- The half-order noise-stability deficit `Δ_ρ(f) = E[D(T_ρ f)] - D(|ρ|)`. -/
noncomputable def deficit {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) : ℝ :=
  expect (fun x => D (noiseOp ρ f x)) - D |ρ|

/-! ## Stage H0: Endpoint Characterization (`|ρ| = 1`) -/

/-- **H0 (`|ρ| = 1` endpoint):** For every `N ≥ 0`, every balanced bounded `f : {-1,1}^N → [-1,1]`,
and every `ρ` with `|ρ| = 1`, we have `Δ_ρ(f) ≥ 0`, with `Δ_ρ(f) = 0` if and only if `f` is Boolean.
(At `ρ = ±1`, `T_1 f = f` and `(T_{-1} f)(x) = f(-x)`, while `D(±1) = 1` and `D(t) > 1` for `|t| < 1`.) -/
def YuHalfEndpointOne : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → |ρ| = 1 →
      0 ≤ deficit ρ f ∧ (deficit ρ f = 0 ↔ IsBoolean f)

/-! ## Stage H1: High-Correlation Regime (`9/10 ≤ |ρ| ≤ 1`, Javanmard–Mirrokni Theorem 1.1) -/

/-- **H1a (High-correlation Boolean inequality):** For every `N ≥ 0`, every balanced Boolean
`f : {-1,1}^N → {-1,1}`, and every `ρ` with `9/10 ≤ |ρ| ≤ 1`, `E[D(T_ρ f)] ≥ D(|ρ|)` (`Δ_ρ(f) ≥ 0`). -/
def YuHalfHighRhoBoolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → 9 / 10 ≤ |ρ| → |ρ| ≤ 1 → 0 ≤ deficit ρ f

/-- **H1b (High-correlation Boolean equality cases):** For every `N ≥ 0`, every balanced Boolean
`f : {-1,1}^N → {-1,1}`, and every `ρ` with `9/10 ≤ |ρ| < 1`, `Δ_ρ(f) = 0` if and only if `f` is a dictator. -/
def YuHalfHighRhoBooleanEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → 9 / 10 ≤ |ρ| → |ρ| < 1 → (deficit ρ f = 0 ↔ IsDictator f)

/-- **H1c (High-correlation bounded inequality):** For every `N ≥ 0`, every balanced bounded
`f : {-1,1}^N → [-1,1]`, and every `ρ` with `9/10 ≤ |ρ| ≤ 1`, `E[D(T_ρ f)] ≥ D(|ρ|)` (`Δ_ρ(f) ≥ 0`). -/
def YuHalfHighRhoBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 9 / 10 ≤ |ρ| → |ρ| ≤ 1 → 0 ≤ deficit ρ f

/-- **H1d (High-correlation bounded equality cases):** For every `N ≥ 0`, every balanced bounded
`f : {-1,1}^N → [-1,1]`, and every `ρ` with `9/10 ≤ |ρ| < 1`, `Δ_ρ(f) = 0` if and only if `f` is a dictator. -/
def YuHalfHighRhoBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 9 / 10 ≤ |ρ| → |ρ| < 1 → (deficit ρ f = 0 ↔ IsDictator f)

/-! ## Stage H2: Full Unconditional Yu `q = 1/2` Conjecture (`ρ ∈ [-1, 1]`) -/

/-- **H2a (Full Yu `q = 1/2` Boolean inequality):** For every `N ≥ 0`, every balanced Boolean
`f : {-1,1}^N → {-1,1}`, and every `ρ ∈ [-1, 1]`, `E[D(T_ρ f)] ≥ D(|ρ|)` (`Δ_ρ(f) ≥ 0`). -/
def YuHalfFullBoolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → |ρ| ≤ 1 → 0 ≤ deficit ρ f

/-- **H2b (Full Yu `q = 1/2` Boolean equality cases):** For every `N ≥ 0`, every balanced Boolean
`f : {-1,1}^N → {-1,1}`, and every `ρ` with `0 < |ρ| < 1`, `Δ_ρ(f) = 0` if and only if `f` is a dictator. -/
def YuHalfFullBooleanEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → 0 < |ρ| → |ρ| < 1 → (deficit ρ f = 0 ↔ IsDictator f)

/-- **H2c (Full Yu `q = 1/2` bounded inequality):** For every `N ≥ 0`, every balanced bounded
`f : {-1,1}^N → [-1,1]`, and every `ρ ∈ [-1, 1]`, `E[D(T_ρ f)] ≥ D(|ρ|)` (`Δ_ρ(f) ≥ 0`). -/
def YuHalfFullBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 → 0 ≤ deficit ρ f

/-- **H2d (Full Yu `q = 1/2` bounded equality cases):** For every `N ≥ 0`, every balanced bounded
`f : {-1,1}^N → [-1,1]`, and every `ρ` with `0 < |ρ| < 1`, `Δ_ρ(f) = 0` if and only if `f` is a dictator. -/
def YuHalfFullBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 → (deficit ρ f = 0 ↔ IsDictator f)

/-! ## Non-Vacuity & Edge-Case Sanity Checks (more in `YuHalf/SpecSanity.lean`) -/

/-- Special values: `D(0) = √2`, `D(1) = 1`, and `D(-1) = 1`. -/
example : D 0 = Real.sqrt 2 ∧ D 1 = 1 ∧ D (-1) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [D]

/-- Dimension `N = 0` edge case: any balanced function on `Fin 0 → Bool` is identically `0`,
hence is bounded, is neither Boolean nor a dictator, and at `ρ = 1` has strictly positive deficit `√2 - 1 > 0`
(so `deficit 1 f = 0 ↔ IsBoolean f` holds as `False ↔ False`). -/
example (f : (Fin 0 → Bool) → ℝ) (hf : IsBalanced f) :
    IsBounded f ∧ ¬ IsBoolean f ∧ ¬ IsDictator f ∧ 0 < deficit 1 f := by
  have huniv : ∀ x : Fin 0 → Bool, (Finset.univ : Finset (Fin 0 → Bool)) = {x} := by
    intro x; ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact i.elim0
  have h0 : ∀ x : Fin 0 → Bool, f x = 0 := by
    intro x
    have h := hf
    rwa [IsBalanced, huniv x, Finset.sum_singleton] at h
  refine ⟨fun x => by rw [h0 x]; norm_num, ?_, fun ⟨i, _⟩ => i.elim0, ?_⟩
  · intro hB
    rcases hB Fin.elim0 with h | h <;> rw [h0] at h <;> norm_num at h
  · have hexp : expect (fun x : Fin 0 → Bool => D (noiseOp 1 f x)) = Real.sqrt 2 := by
      rw [expect, huniv Fin.elim0, Finset.sum_singleton]
      norm_num [noiseOp, h0, D]
    rw [deficit, hexp]
    have hD1 : D |(1 : ℝ)| = 1 := by norm_num [D]
    rw [hD1]
    have h2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith

/-- Dimension `N = 1`: the coordinate dictator `x ↦ x_0` is balanced, Boolean, bounded, and a dictator. -/
example :
    let f : (Fin 1 → Bool) → ℝ := fun x => if x 0 then 1 else -1
    IsBalanced f ∧ IsBoolean f ∧ IsBounded f ∧ IsDictator f := by
  intro f
  refine ⟨?_, ?_, ?_, ⟨0, Or.inl fun _ => rfl⟩⟩
  · have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => true, fun _ => false} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases hx : x 0 = true
      · left; funext i; fin_cases i; exact hx
      · right; funext i; fin_cases i; exact Bool.eq_false_iff.mpr hx
    rw [IsBalanced, huniv, Finset.sum_pair]
    · simp [f]
    · intro h
      have := congrFun h 0
      simp at this
  · intro x; simp only [f]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  · intro x; simp only [f]; split_ifs <;> norm_num

end YuHalf.Spec


