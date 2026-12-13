-- Prove2me | Definitions.hex_00.hex_3e.Def_YuHalf_CB201
-- name    : YuHalf_CB201
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-13T02:17:40.569405+00:00
-- url     : https://prove2.me/theorems/003e6823-7520-50a0-a10e-ec1c50ce391d

import Mathlib.Data.Real.Basic

import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Data.Fin.Basic

import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum

import Mathlib.Tactic.FinCases

import Mathlib.Tactic.SplitIfs

import Mathlib.Data.Fin.Fin2

import Mathlib.Data.Finset.Insert

import Mathlib.Data.Fintype.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.EuclideanDomain.Defs

import Mathlib.Algebra.Order.GroupWithZero.Basic

import Mathlib.Algebra.Order.Ring.Canonical

import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Computability.Primrec.Basic

import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.SetTheory.Cardinal.Divisibility

import Mathlib.Tactic.Ring

import Mathlib.Tactic.Positivity

import Mathlib.Tactic.GCongr

import Mathlib.Algebra.Polynomial.FieldDivision

import Mathlib.Analysis.Complex.UnitDisc.Basic

import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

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

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# QStab: specification (trusted statement file)

Statements of the half-order (`q = 1/2`) dictator inequality for balanced bounded functions on the discrete cube,
as proved in

* (M) the manuscript *"Tsallis q-stability below one"* (v6), Section 7 (`|ρ| ≤ 1/4`), with
* (C) its verified corrections (`corrections_and_improvements.tex`), Proposition `small`, Lemma `hull`,
  Theorem `flow`, Proposition `induction` and Theorem `half` (`|ρ| ≤ R_old`), and
* (U) the final paper of the AI-assisted research loop, Theorem `universal` (`|ρ| ≤ R_*`).

This file contains only definitions and the headline statements, each as a `def … : Prop`. The proofs live in
other files; `QStab/Headline.lean` proves each headline with a theorem whose type is literally the `Prop` below.

## The model

* A point of the cube `{-1, 1}^N` is `x : Fin N → Bool`, with `true` read as `+1` and `false` as `-1`; every
  `N ≥ 0` is allowed.
* The uniform average is `expect f = 2^{-N} Σ_x f x`.
* `f` is *balanced* if `Σ_x f x = 0` and *bounded* if `|f x| ≤ 1` for all `x`. (In the papers' notation
  `g = (1 + f)/2` is a balanced `[0,1]`-valued function; Boolean `f` correspond to `{0,1}`-valued `g`.)
* The noise operator is the Bonami–Beckner operator, given by its kernel: each coordinate of `y` agrees with the
  corresponding coordinate of `x` with probability `(1 + ρ)/2`, independently:
  `T_ρ f (x) = Σ_y (∏_i k_ρ(x_i, y_i)) f(y)` with `k_ρ(a, b) = (1+ρ)/2` if `a = b` and `(1-ρ)/2` otherwise.
  (Equivalently `T_ρ χ_S = ρ^{|S|} χ_S` on Walsh characters; this is proved outside the specification.)
* `D(t) = √(1 + √(1 - t²))`. For `|t| ≤ 1` this equals `√((1+t)/2) + √((1-t)/2)`, so
  `E D(T_ρ f) = E[√(T_ρ g) + √(1 - T_ρ g)]` and `D(|ρ|) = D_{1/2}(|ρ|)` in the papers' notation.
* The half-order deficit is `Δ_ρ(f) = E D(T_ρ f) - D(|ρ|)`.
* A dictator is `f = ±x_i`, i.e. `f x = 1` if `x i = true` and `-1` otherwise, or its negative.

## The headlines

For a radius `R`, `DictatorInequality R` says `Δ_ρ(f) ≥ 0` for every `N`, every balanced bounded `f` and every
`ρ` with `|ρ| ≤ R`; `EqualityOnlyDictators R` says that for `0 < |ρ| ≤ R` a balanced bounded `f` has
`Δ_ρ(f) = 0` if and only if it is a dictator. The radii are `1/4`, `R_old = √(1 - ((11139/10000)² - 1)²)`
(≈ 0.9705814) and `R_* = √974422714959 / 10⁶` (≈ 0.9871285), and two intermediate radii
`√(1 - (r² - 1)²)` with `r = 109/100` (≈ 0.98215) and `r = 108/100` (≈ 0.98606).
-/

namespace QStab.Spec

/-! ## The cube, averages, balanced and bounded functions -/

/-- The uniform average `E f = 2^{-N} Σ_{x ∈ {-1,1}^N} f(x)` of a real function on the cube. -/
noncomputable def expect {N : ℕ} (f : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / 2 ^ N

/-- `f` is balanced: `E f = 0`, i.e. `Σ_x f x = 0`. -/
def IsBalanced {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∑ x, f x = 0

/-- `f` is bounded: all values lie in `[-1, 1]`. -/
def IsBounded {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∀ x, |f x| ≤ 1

/-- `f` is a dictator: `f = x_i` or `f = -x_i` for some coordinate `i`, where `x_i = 1` if `x i = true` and
`x_i = -1` if `x i = false`. -/
def IsDictator {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∃ i : Fin N, (∀ x, f x = if x i then 1 else -1) ∨ (∀ x, f x = if x i then -1 else 1)

/-! ## The noise operator -/

/-- The Bonami–Beckner noise kernel `∏_i k_ρ(x_i, y_i)`, where `k_ρ(a, b) = (1 + ρ)/2` if `a = b` and
`(1 - ρ)/2` otherwise. For `ρ ∈ [-1, 1]` this is the probability that a `ρ`-correlated copy of `x` equals `y`. -/
noncomputable def noiseKernel {N : ℕ} (ρ : ℝ) (x y : Fin N → Bool) : ℝ :=
  ∏ i, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2

/-- The noise operator `T_ρ f (x) = Σ_y noiseKernel ρ x y · f(y)` (the expectation of `f` at a `ρ`-correlated
copy of `x`). -/
noncomputable def noiseOp {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  ∑ y, noiseKernel ρ x y * f y

/-! ## The half-order functional -/

/-- `D(t) = √(1 + √(1 - t²))`; for `|t| ≤ 1` it equals `√((1+t)/2) + √((1-t)/2)`. (`Real.sqrt` of a negative
number is `0`; in every headline, the hypotheses ensure that both arguments supplied to `D` lie in `[-1,1]`.) -/
noncomputable def D (t : ℝ) : ℝ :=
  Real.sqrt (1 + Real.sqrt (1 - t ^ 2))

/-- The half-order deficit `Δ_ρ(f) = E D(T_ρ f) - D(|ρ|)`. -/
noncomputable def deficit {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) : ℝ :=
  expect (fun x => D (noiseOp ρ f x)) - D |ρ|

/-! ## The radii -/

/-- `R_old = √(1 - ((11139/10000)² - 1)²) ≈ 0.97058140` (the endpoint of (C), Theorem `half`; it is the
correlation `ρ` with `D(ρ) = 11139/10000`). -/
noncomputable def R_old : ℝ :=
  Real.sqrt (1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2)

/-- `R_* = √974422714959 / 10⁶ ≈ 0.98712852` (the endpoint of (U), Theorem `universal`; it is the correlation
`ρ` with `D(ρ) = 1077/1000`). -/
noncomputable def R_star : ℝ :=
  Real.sqrt 974422714959 / 10 ^ 6

/-- `√(1 - ((109/100)² - 1)²) ≈ 0.98215`: the correlation `ρ` with `D(ρ) = 109/100` (intermediate radius). -/
noncomputable def R_109 : ℝ :=
  Real.sqrt (1 - ((109 / 100 : ℝ) ^ 2 - 1) ^ 2)

/-- `√(1 - ((108/100)² - 1)²) ≈ 0.98606`: the correlation `ρ` with `D(ρ) = 108/100` (intermediate radius). -/
noncomputable def R_108 : ℝ :=
  Real.sqrt (1 - ((108 / 100 : ℝ) ^ 2 - 1) ^ 2)

/-! ## The two statement schemes -/

/-- The dictator inequality up to radius `R`: for every `N`, every balanced bounded `f : {-1,1}^N → [-1,1]`
and every `ρ` with `|ρ| ≤ R`, `E D(T_ρ f) ≥ D(|ρ|)`, i.e. `Δ_ρ(f) ≥ 0`. -/
def DictatorInequality (R : ℝ) : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ R → 0 ≤ deficit ρ f

/-- The equality cases up to radius `R`: for every `N`, every balanced bounded `f` and every `ρ` with
`0 < |ρ| ≤ R`, `Δ_ρ(f) = 0` holds if and only if `f` is a dictator. -/
def EqualityOnlyDictators (R : ℝ) : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| ≤ R → (deficit ρ f = 0 ↔ IsDictator f)

/-! ## Headlines -/

/-- **S1** ((M) Section 7 with (C) Proposition `small` and Lemma `hull`): the dictator inequality for
`|ρ| ≤ 1/4`. -/
def HalfOrderQuarter : Prop :=
  DictatorInequality (1 / 4)

/-- **S1e**: for `0 < |ρ| ≤ 1/4`, equality holds only for dictators. -/
def HalfOrderQuarterEquality : Prop :=
  EqualityOnlyDictators (1 / 4)

/-- **S2** ((C) Theorem `half`): the dictator inequality for `|ρ| ≤ R_old`. -/
def HalfOrderOld : Prop :=
  DictatorInequality R_old

/-- **S2e**: for `0 < |ρ| ≤ R_old`, equality holds only for dictators. -/
def HalfOrderOldEquality : Prop :=
  EqualityOnlyDictators R_old

/-- **S3a** (intermediate): the dictator inequality for `|ρ| ≤ R_109`. -/
def HalfOrder109 : Prop :=
  DictatorInequality R_109

/-- **S3a-e**: for `0 < |ρ| ≤ R_109`, equality holds only for dictators. -/
def HalfOrder109Equality : Prop :=
  EqualityOnlyDictators R_109

/-- **S3b** (intermediate): the dictator inequality for `|ρ| ≤ R_108`. -/
def HalfOrder108 : Prop :=
  DictatorInequality R_108

/-- **S3b-e**: for `0 < |ρ| ≤ R_108`, equality holds only for dictators. -/
def HalfOrder108Equality : Prop :=
  EqualityOnlyDictators R_108

/-- **S3** ((U) Theorem `universal`): the dictator inequality for `|ρ| ≤ R_*`. -/
def HalfOrderStar : Prop :=
  DictatorInequality R_star

/-- **S3e**: for `0 < |ρ| ≤ R_*`, equality holds only for dictators. -/
def HalfOrderStarEquality : Prop :=
  EqualityOnlyDictators R_star

/-! ## Sanity checks (more in `QStab/SpecSanity.lean`) -/

/-- `D(0) = √2` and `D(1) = 1`. -/
example : D 0 = Real.sqrt 2 ∧ D 1 = 1 := by
  constructor
  · norm_num [D]
  · norm_num [D]

/-- The radii are ordered: `1/4 < R_old < R_109 < R_108 < R_* < 1`. -/
example : (1 / 4 : ℝ) < R_old ∧ R_old < R_109 ∧ R_109 < R_108 ∧ R_108 < R_star ∧ R_star < 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [R_old, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [R_old, R_109]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [R_109, R_108]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [R_108, R_star, lt_div_iff₀ (by norm_num),
      show (10 : ℝ) ^ 6 = Real.sqrt (10 ^ 12) by
        rw [show (10 : ℝ) ^ 12 = (10 ^ 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [R_star, div_lt_one (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num

/-- `R_old` is approximately `0.97058`, and `R_*` approximately `0.98713`. -/
example : (97058 / 100000 : ℝ) < R_old ∧ R_old < 97059 / 100000 ∧
    (98712 / 100000 : ℝ) < R_star ∧ R_star < 98713 / 100000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [R_old, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [R_old, Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [R_star, lt_div_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]; norm_num
  · rw [R_star, div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num

/-- On the cube `{-1,1}^1` the coordinate function `x_0` is a dictator, and on `{-1,1}^0` nothing is. -/
example : IsDictator (N := 1) (fun x => if x 0 then 1 else -1) ∧
    ∀ f : (Fin 0 → Bool) → ℝ, ¬ IsDictator f := by
  refine ⟨⟨0, Or.inl fun _ => rfl⟩, fun f ⟨i, _⟩ => i.elim0⟩

end QStab.Spec

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-!
# Exact rational arithmetic over `Nat` for kernel-checked certificates: computational core (toolkit)

This file imports nothing beyond Lean core, so that certificate files (which only need the checker) load
instantly; the real-number semantics and soundness lemmas are in `QStab.Cert.NatRat`.

* `NQ`: a nonnegative rational `n / d`, stored as two `Nat`s with a proof of `0 < d` (not necessarily reduced),
  with addition, multiplication, truncated subtraction `max 0 (x - y)`, powers, comparisons, `max`/`min`,
  halving and `gcd` normalisation. All operations call the kernel-accelerated `Nat` primitives directly
  (`Nat.add`, `Nat.mul`, …): under `decide +kernel` this is about 3× faster than going through the
  `HAdd`/`HMul` instances, and about 20× faster than Mathlib's `ℚ` (measured in `scratch/w7/bench_*.lean`).
* `ZP`: a signed integer `p - n` stored as two `Nat`s (no `Int` in the hot path).
* `iroot k t`: an *unchecked candidate* for the floor `k`-th root of `t`, by Newton's iteration from above with
  fuel `200`. It may exhaust its fuel and is NOT necessarily the floor root (e.g. `iroot 512 (2^4608) = 624`,
  while the floor root is `512`; regression `iroot_not_floor_regression` in `QStab.Cert.NatRatTest`). No
  property of `iroot` is used anywhere.
* `ru k x`: a *validated* upper `k`-th root of `x` on the grid `2^{-40} ℕ`, for positive degree `k`: the
  candidate `m = iroot k ⌊2^{40k} x⌋ + 1` is kept only if the exact power check `⌊2^{40k} x⌋ < m^k` succeeds,
  otherwise the always valid fallback `⌊2^{40k} x⌋ + 1` is used; hence `x < (ru k x)^k` for every `0 < k`
  (`ru_spec` in `QStab.Cert.NatRat`). It agrees with the upper root `(⌊⌊2^{40k} x⌋^{1/k}⌋ + 1) / 2^{40}` of
  `small_noise.py` whenever the Newton candidate is the floor root, which is not guaranteed.
-/

set_option autoImplicit false

namespace QStab.Cert

/-! ## Nonnegative rationals -/

/-- A nonnegative rational `n / d` with `0 < d` (not necessarily reduced). -/
structure NQ where
  /-- numerator -/
  n : Nat
  /-- denominator -/
  d : Nat
  /-- the denominator is positive -/
  hd : 0 < d

namespace NQ

/-- The natural number `k`. -/
def ofNat (k : Nat) : NQ := ⟨k, 1, Nat.one_pos⟩

/-- Sum. -/
def add (x y : NQ) : NQ :=
  ⟨Nat.add (Nat.mul x.n y.d) (Nat.mul y.n x.d), Nat.mul x.d y.d, Nat.mul_pos x.hd y.hd⟩

/-- Product. -/
def mul (x y : NQ) : NQ := ⟨Nat.mul x.n y.n, Nat.mul x.d y.d, Nat.mul_pos x.hd y.hd⟩

/-- Truncated difference `max 0 (x - y)`. -/
def tsub (x y : NQ) : NQ :=
  ⟨Nat.sub (Nat.mul x.n y.d) (Nat.mul y.n x.d), Nat.mul x.d y.d, Nat.mul_pos x.hd y.hd⟩

/-- Power. -/
def pow (x : NQ) (k : Nat) : NQ := ⟨Nat.pow x.n k, Nat.pow x.d k, Nat.pow_pos x.hd⟩

/-- Half. -/
def half (x : NQ) : NQ := ⟨x.n, Nat.mul 2 x.d, Nat.mul_pos Nat.two_pos x.hd⟩

/-- `x ≤ y`. -/
def ble (x y : NQ) : Bool := Nat.ble (Nat.mul x.n y.d) (Nat.mul y.n x.d)

/-- `x < y`. -/
def blt (x y : NQ) : Bool := Nat.blt (Nat.mul x.n y.d) (Nat.mul y.n x.d)

/-- Maximum. -/
def max (x y : NQ) : NQ := cond (ble x y) y x

/-- Minimum. -/
def min (x y : NQ) : NQ := cond (ble x y) x y

/-- Division of numerator and denominator by their `gcd` (same value). -/
def norm (x : NQ) : NQ :=
  ⟨Nat.div x.n (Nat.gcd x.n x.d), Nat.div x.d (Nat.gcd x.n x.d),
    Nat.div_pos (Nat.le_of_dvd x.hd (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ x.hd)⟩

end NQ

/-! ## Signed integers as differences of naturals -/

/-- The integer `p - n`. -/
structure ZP where
  /-- positive part -/
  p : Nat
  /-- negative part -/
  n : Nat

namespace ZP

/-- Sum. -/
def add (x y : ZP) : ZP := ⟨Nat.add x.p y.p, Nat.add x.n y.n⟩

/-- Negation. -/
def neg (x : ZP) : ZP := ⟨x.n, x.p⟩

/-- Product with a natural number. -/
def mulNat (x : ZP) (c : Nat) : ZP := ⟨Nat.mul x.p c, Nat.mul x.n c⟩

/-- `x ≤ T` for a natural number `T`. -/
def leNat (x : ZP) (T : Nat) : Bool := Nat.ble x.p (Nat.add T x.n)

end ZP

/-! ## Integer root candidates and validated `2^{-40}`-grid upper roots (cf. `small_noise.py`) -/

/-- Newton's step `x ↦ ⌊((k-1)x + ⌊t / x^{k-1}⌋) / k⌋` for `k`-th roots of `t`, iterated while it strictly
decreases and for at most `fuel` steps. The result is an unchecked candidate: if the fuel runs out first it need
not be the floor root. -/
def irootAux (k t : Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
    let y := Nat.div (Nat.add (Nat.mul (Nat.sub k 1) x) (Nat.div t (Nat.pow x (Nat.sub k 1)))) k
    cond (Nat.blt y x) (irootAux k t fuel y) x

/-- An unchecked candidate for the floor `k`-th root of `t` (`0` for `t = 0`): `irootAux` with fuel `200`,
started at the power of two `2^{⌊log₂ t / k⌋ + 1} > t^{1/k}` (for `0 < k`). The fuel may run out before the
iteration converges, so the result is NOT necessarily the floor root: `iroot 512 (2^4608) = 624`, while
`⌊(2^4608)^{1/512}⌋ = 512` (`QStab.Cert.iroot_not_floor_regression`). Only used to *propose* roots: every use
is validated by an exact power check (`ruOfT`). -/
def iroot (k t : Nat) : Nat :=
  cond (Nat.beq t 0) 0 (irootAux k t 200 (Nat.pow 2 (Nat.add (Nat.div (Nat.log2 t) k) 1)))

/-- A validated upper `k`-th root of `t`: the candidate `m = iroot k t + 1` if the exact power check `t < m^k`
succeeds, otherwise the fallback `t + 1`; for `0 < k` either way `t < (ruOfT k t)^k` (`ruOfT_spec`). -/
def ruOfT (k t : Nat) : Nat :=
  let m := Nat.add (iroot k t) 1
  cond (Nat.blt t (Nat.pow m k)) m (Nat.add t 1)

/-- Numerator of the validated upper root of `x`: `ruOfT k ⌊2^{40k} x⌋`. -/
def ruNum (k : Nat) (x : NQ) : Nat :=
  ruOfT k (Nat.div (Nat.mul x.n (Nat.pow 2 (Nat.mul 40 k))) x.d)

/-- A validated upper `k`-th root of `x` on the grid `2^{-40} ℕ`: `ru k x = ruOfT k ⌊2^{40k} x⌋ / 2^{40}`, so
that `x < (ru k x)^k` for every `0 < k` (`ru_spec`). It equals the upper root `(⌊⌊2^{40k} x⌋^{1/k}⌋ + 1) / 2^{40}`
of `small_noise.py` whenever the Newton candidate `iroot` is the floor root, which is not guaranteed. -/
def ru (k : Nat) (x : NQ) : NQ := ⟨ruNum k x, Nat.pow 2 40, Nat.pow_pos Nat.two_pos⟩

end QStab.Cert

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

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

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-!
# Branch-and-bound over a stored bisection tree (toolkit)

A certificate tree `BTree` records the shape of a branch-and-bound run (leaf or split). The checker
`BTree.check refine split leafOK t b` walks it: at every node the box is first *refined* (e.g. clipped by
necessary conditions of the domain), then either the leaf test is run on the refined box, or the refined box
is split in two and both children are checked. The split rule itself (axis, midpoint) is computed by the
checker, so the tree only stores one bit per node.

`BTree.check_sound`: if the checker returns `true`, every point of the initial box that lies in the domain
satisfies the goal, provided refinement keeps the domain points, splitting covers the box, and the leaf test
is sound. Generic in the box type, the point type, the domain and the goal.
-/

set_option autoImplicit false

namespace QStab.Cert

/-- The shape of a bisection tree: `l` is a leaf, `n t₁ t₂` a split node. -/
inductive BTree where
  | l : BTree
  | n : BTree → BTree → BTree

namespace BTree

/-- Number of nodes. -/
def size : BTree → Nat
  | l => 1
  | n t₁ t₂ => size t₁ + size t₂ + 1

/-- Depth (a leaf has depth `0`). -/
def depth : BTree → Nat
  | l => 0
  | n t₁ t₂ => Nat.max (depth t₁) (depth t₂) + 1

section Check

variable {Box : Type} (refine : Box → Box) (split : Box → Box × Box) (leafOK : Box → Bool)

/-- The branch-and-bound checker. -/
def check : BTree → Box → Bool
  | l, b => leafOK (refine b)
  | n t₁ t₂, b =>
    let s := split (refine b)
    check t₁ s.1 && check t₂ s.2

/-- Soundness of the branch-and-bound checker. -/
theorem check_sound {Pt : Type} (mem : Box → Pt → Prop) (Dom Goal : Pt → Prop)
    (hrefine : ∀ b p, mem b p → Dom p → mem (refine b) p)
    (hsplit : ∀ b p, mem b p → mem (split b).1 p ∨ mem (split b).2 p)
    (hleaf : ∀ b, leafOK b = true → ∀ p, mem b p → Dom p → Goal p) :
    ∀ (t : BTree) (b : Box), check refine split leafOK t b = true →
      ∀ p, mem b p → Dom p → Goal p := by
  intro t
  induction t with
  | l =>
    intro b h p hp hD
    exact hleaf _ h p (hrefine b p hp hD) hD
  | n t₁ t₂ ih₁ ih₂ =>
    intro b h p hp hD
    simp only [check, Bool.and_eq_true] at h
    rcases hsplit _ p (hrefine b p hp hD) with h1 | h2
    · exact ih₁ _ h.1 p h1 hD
    · exact ih₂ _ h.2 p h2 hD

end Check

end BTree

end QStab.Cert

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-!
# `YuHalf.Cert.Ball96`: Outward-Rounded 96-Bit Fixed-Point Ball Arithmetic (Computational Core)

Pure Lean 4 core (`Init` only — zero Mathlib imports) so that certificate shards replayed with
`decide +kernel` compile in seconds and exercise only GMP-backed kernel `Nat` primitives.

A ball `a = ⟨M, R, ok⟩ : B` denotes, when `ok = true`, the closed real interval with
* midpoint `m = (M - 2^192) / 2^96`, and
* radius `r = R / 2^96`
(`ok = false` means "no information"; see `YuHalf.Cert.Bmem` in `YuHalf/Cert/Ball96Sound.lean`).

With `O = 2^192` (`B.cO`) and `S = 2^96` (`B.cS`), every saturating `Nat.sub` whose mathematical
value could be negative folds its reversed residual into the radius, making all raw operations
sound for every input ball without range assumptions. Both `B.sqrt` and `B.sqrtNonneg` use
endpoint monotonicity `[√lo, √hi]` with an untrusted bit-scaled Newton guess whose error is
bounded *a posteriori* by `sqrtE s N = ⌊|s² - N| / s⌋ + 1` (`≤ 2` ulps of `2⁻⁹⁶` across `[2⁻⁹⁶, 2⁶⁰]`).
-/

namespace YuHalf.Cert

/-- Short-circuiting Boolean conjunction via `Bool.casesOn` (kernel-friendly). -/
def band (x y : Bool) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) x false (Bool.casesOn (motive := fun _ => Bool) y false true)

/-- Short-circuiting Boolean disjunction via `Bool.casesOn`. -/
def bor (x y : Bool) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) x (Bool.casesOn (motive := fun _ => Bool) y false true) true

/-- Conditional `if c then t else e` via `Bool.casesOn`. -/
def bsel {α : Type} (c : Bool) (t e : α) : α :=
  Bool.casesOn (motive := fun _ => α) c e t

/-- Outward-rounded 96-bit fixed-point ball: `m = (M - 2^192) / 2^96`, `r = R / 2^96`. -/
structure B where
  M : Nat
  R : Nat
  ok : Bool
  deriving Repr, DecidableEq

namespace B

/-- `S = 2^96`. -/
def cS : Nat := 79228162514264337593543950336

/-- `O = 2^192`. -/
def cO : Nat := 6277101735386680763835789423207666416102355444464034512896

/-- `2O = 2^193`. -/
def cO2 : Nat := 12554203470773361527671578846415332832204710888928069025792

/-- `O² + O·S = 2^384 + 2^288`. -/
def cC : Nat := 39402006196394479212279040100640937041489525912620828916095114244346177922294558328854730231778075137819161365839872

/-- `2O² + O·S = 2^385 + 2^288`. -/
def cC2 : Nat := 78804012392788958424558080200784550846569265183086275584043407648591899693791768940268996486662990778625789356146688

/-- `|M - O| = |m| · 2^96`. -/
def am (a : B) : Nat := Nat.add (Nat.sub a.M cO) (Nat.sub cO a.M)

/-! ## Exact & Outward-Rounded Constants -/

/-- Exact `0`. -/
def zero : B := ⟨cO, 0, true⟩

/-- Exact `1`. -/
def one : B := ⟨Nat.add cO cS, 0, true⟩

/-- Exact `2`. -/
def two : B := ⟨Nat.add cO (Nat.shiftLeft cS 1), 0, true⟩

/-- Exact `3`. -/
def three : B := ⟨Nat.add cO (Nat.mul 3 cS), 0, true⟩

/-- Exact `4`. -/
def four : B := ⟨Nat.add cO (Nat.shiftLeft cS 2), 0, true⟩

/-- Exact `1/2`. -/
def half : B := ⟨Nat.add cO (Nat.shiftRight cS 1), 0, true⟩

/-- Outward-rounded ball enclosing `(n : ℝ) / (d : ℝ)` (also valid for `d = 0`, where `n / 0 = 0`). -/
def ofRat (n : Int) (d : Nat) : B :=
  match n with
  | Int.ofNat k =>
    ⟨Nat.add cO (Nat.div (Nat.shiftLeft k 96) d),
      bsel (Nat.beq (Nat.mod (Nat.shiftLeft k 96) d) 0) 0 1, true⟩
  | Int.negSucc k =>
    ⟨Nat.sub cO (Nat.div (Nat.shiftLeft (Nat.add k 1) 96) d),
      Nat.add (bsel (Nat.beq (Nat.mod (Nat.shiftLeft (Nat.add k 1) 96) d) 0) 0 1)
        (Nat.sub (Nat.div (Nat.shiftLeft (Nat.add k 1) 96) d) cO), true⟩

/-- Exact (for `e ≤ 96`) or 1-ulp enclosure of `n / 2^e`. -/
def ofDyadic (n : Int) (e : Nat) : B :=
  ofRat n (Nat.shiftLeft 1 e)

/-- Exact integer ball `(n : ℝ)`. -/
def ofInt (n : Int) : B :=
  ofRat n 1

/-! ## Interval-Bound Constructor (`fromShifted`) for `hull`, `min`, `max`, `sqrt` -/

/-- Construct a ball enclosing any `x` with `loShift - shift ≤ x · 2^96 + 2^192 ≤ hiExact`. -/
def fromShifted (loShift hiExact shift : Nat) (k : Bool) : B :=
  ⟨Nat.shiftRight (Nat.sub (Nat.add loShift hiExact) shift) 1,
    Nat.add
      (Nat.add (Nat.shiftRight (Nat.sub (Nat.add hiExact shift) loShift) 1) 2)
      (Nat.add (Nat.sub shift (Nat.add loShift hiExact))
        (Nat.sub loShift (Nat.add hiExact shift))),
    k⟩

def natMin (x y : Nat) : Nat := bsel (Nat.blt x y) x y

def natMax (x y : Nat) : Nat := bsel (Nat.blt x y) y x

/-- Raw convex hull enclosing `[min x y, max x y]` for `x ∈ a`, `y ∈ b`. -/
def hullR (a b : B) (k : Bool) : B :=
  fromShifted
    (natMin (Nat.add a.M b.R) (Nat.add b.M a.R))
    (natMax (Nat.add a.M a.R) (Nat.add b.M b.R))
    (Nat.add a.R b.R)
    k

/-- Raw enclosure of `max x y`. -/
def maxR (a b : B) (k : Bool) : B :=
  fromShifted
    (natMax (Nat.add a.M b.R) (Nat.add b.M a.R))
    (natMax (Nat.add a.M a.R) (Nat.add b.M b.R))
    (Nat.add a.R b.R)
    k

/-- Raw enclosure of `min x y`. -/
def minR (a b : B) (k : Bool) : B :=
  fromShifted
    (natMin (Nat.add a.M b.R) (Nat.add b.M a.R))
    (natMin (Nat.add a.M a.R) (Nat.add b.M b.R))
    (Nat.add a.R b.R)
    k

/-! ## Raw Field Operations -/

/-- Raw sum `x + y`. -/
def addR (a b : B) (k : Bool) : B :=
  ⟨Nat.sub (Nat.add a.M b.M) cO, Nat.add (Nat.add a.R b.R) (Nat.sub cO (Nat.add a.M b.M)), k⟩

/-- Raw negation `-x`. -/
def negR (a : B) (k : Bool) : B :=
  ⟨Nat.sub cO2 a.M, Nat.add a.R (Nat.sub a.M cO2), k⟩

/-- Raw difference `x - y`. -/
def subR (a b : B) (k : Bool) : B :=
  addR a (negR b true) k

/-- Raw product `x * y`. -/
def mulR (a b : B) (k : Bool) : B :=
  ⟨Nat.shiftRight (Nat.sub (Nat.add (Nat.mul a.M b.M) cC) (Nat.shiftLeft (Nat.add a.M b.M) 192)) 96,
    Nat.add
      (Nat.add (Nat.shiftRight (Nat.add (Nat.mul (am a) b.R) (Nat.mul (Nat.add (am b) b.R) a.R)) 96) 3)
      (Nat.shiftRight (Nat.sub (Nat.shiftLeft (Nat.add a.M b.M) 192) (Nat.add (Nat.mul a.M b.M) cC)) 96), k⟩

/-- Validity of `inv`: `r < |m|` (ball strictly avoids `0`). -/
def invV (a : B) : Bool := Nat.blt a.R (am a)

/-- Denominator `|M - O|² - R²` of symmetric `1 / x` enclosure. -/
def invD (a : B) : Nat := Nat.sub (Nat.mul (am a) (am a)) (Nat.mul a.R a.R)

/-- Raw symmetric inverse `1 / x` (valid when `invV a = true`). -/
def invR (a : B) (k : Bool) : B :=
  ⟨Nat.sub (Nat.add cO (Nat.div (Nat.shiftLeft (Nat.sub a.M cO) 192) (invD a)))
      (Nat.div (Nat.shiftLeft (Nat.sub cO a.M) 192) (invD a)),
    Nat.add (Nat.add (Nat.div (Nat.shiftLeft a.R 192) (invD a)) 3)
      (Nat.sub (Nat.div (Nat.shiftLeft (Nat.sub cO a.M) 192) (invD a))
        (Nat.add cO (Nat.div (Nat.shiftLeft (Nat.sub a.M cO) 192) (invD a)))), k⟩

/-! ## Endpoint Square Root (`sqrt` and `sqrtNonneg`) -/

/-- Untrusted bit-scaled initial guess `≈ 2^{⌊log₂ N / 2⌋}` for `√N` (pure `Nat` shifts/comparisons). -/
def initSqrt (N : Nat) : Nat :=
  let s7 := bsel (Nat.blt (Nat.shiftRight N 192) 1) 0 96
  let N7 := Nat.shiftRight N (Nat.shiftLeft s7 1)
  let s6 := bsel (Nat.blt (Nat.shiftRight N7 128) 1) 0 64
  let N6 := Nat.shiftRight N7 (Nat.shiftLeft s6 1)
  let s5 := bsel (Nat.blt (Nat.shiftRight N6 64) 1) 0 32
  let N5 := Nat.shiftRight N6 (Nat.shiftLeft s5 1)
  let s4 := bsel (Nat.blt (Nat.shiftRight N5 32) 1) 0 16
  let N4 := Nat.shiftRight N5 (Nat.shiftLeft s4 1)
  let s3 := bsel (Nat.blt (Nat.shiftRight N4 16) 1) 0 8
  let N3 := Nat.shiftRight N4 (Nat.shiftLeft s3 1)
  let s2 := bsel (Nat.blt (Nat.shiftRight N3 8) 1) 0 4
  let N2 := Nat.shiftRight N3 (Nat.shiftLeft s2 1)
  let s1 := bsel (Nat.blt (Nat.shiftRight N2 4) 1) 0 2
  let N1 := Nat.shiftRight N2 (Nat.shiftLeft s1 1)
  let s0 := bsel (Nat.blt (Nat.shiftRight N1 2) 1) 0 1
  Nat.shiftLeft 1 (Nat.add s7 (Nat.add s6 (Nat.add s5 (Nat.add s4 (Nat.add s3 (Nat.add s2 (Nat.add s1 s0)))))))

/-- One untrusted Heron/Newton step. -/
def nstep (N x : Nat) : Nat := Nat.shiftRight (Nat.add x (Nat.div N x)) 1

/-- Seven untrusted Heron/Newton steps from `initSqrt N`. -/
def newton (N : Nat) : Nat :=
  nstep N (nstep N (nstep N (nstep N (nstep N (nstep N (nstep N (initSqrt N)))))))

/-- A posteriori error bound `⌊|s² - N| / s⌋ + 1 > |√N - s|` for `s > 0`. -/
def sqrtE (s N : Nat) : Nat :=
  let s2 := Nat.mul s s
  Nat.add (Nat.div (Nat.add (Nat.sub s2 N) (Nat.sub N s2)) s) 1

/-- Validity of positive integer `√(X · S)`: either `X = 0` or `0 < newton (X · S)`. -/
def sqrtPtV (X : Nat) : Bool :=
  bsel (Nat.beq X 0) true (Nat.blt 0 (newton (Nat.shiftLeft X 96)))

/-- Certified integer lower bound `≤ √(X · 2^96)` when `sqrtPtV X = true`. -/
def sqrtLoNat (X : Nat) : Nat :=
  let N := Nat.shiftLeft X 96
  let s := newton N
  bsel (Nat.beq X 0) 0 (Nat.sub s (sqrtE s N))

/-- Certified integer upper bound `≥ √(X · 2^96)` when `sqrtPtV X = true`. -/
def sqrtHiNat (X : Nat) : Nat :=
  let N := Nat.shiftLeft X 96
  let s := newton N
  bsel (Nat.beq X 0) 0 (Nat.add s (sqrtE s N))

/-- `loNat a = max(0, M - (cO + R))` (`max(0, m - r) · 2^96`). -/
def loNat (a : B) : Nat := Nat.sub a.M (Nat.add cO a.R)

/-- `hiNat a = max(0, (M + R) - cO)` (`max(0, m + r) · 2^96`). -/
def hiNat (a : B) : Nat := Nat.sub (Nat.add a.M a.R) cO

/-- Validity of `sqrtNonneg` (valid for ALL real balls; only checks `s > 0` at nonzero endpoints). -/
def sqrtNonnegV (a : B) : Bool :=
  band (sqrtPtV (loNat a)) (sqrtPtV (hiNat a))

/-- Validity of strict `sqrt`: additionally certifies `r < m` (`0 < x` for all `x ∈ a`). -/
def sqrtV (a : B) : Bool :=
  band (Nat.blt a.R (Nat.sub a.M cO)) (sqrtNonnegV a)

/-- Construct a nonnegative ball enclosing `[lo / 2^96, hi / 2^96]` with zero negative spillover:
for `lo ≤ hi`, `mid = ⌊(lo + hi + 1) / 2⌋ ≥ lo` and `rad = mid - lo`, so `M - R = cO + lo ≥ cO`
exactly (`fromNonnegBounds 0 0 true = zero` with `R = 0`), and `M + R = cO + 2·mid - lo ≥ cO + hi`. -/
def fromNonnegBounds (lo hi : Nat) (k : Bool) : B :=
  let mid := Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1
  let rad := natMax (Nat.sub mid lo) (Nat.sub hi mid)
  ⟨Nat.add cO mid, rad, k⟩

/-- Raw endpoint enclosure of `Real.sqrt x` (`= √(max(0, x))` in Mathlib). -/
def sqrtNonnegR (a : B) (k : Bool) : B :=
  fromNonnegBounds (sqrtLoNat (loNat a)) (sqrtHiNat (hiNat a)) k

/-- Raw endpoint enclosure of `Real.sqrt x` on strictly positive balls. -/
def sqrtR (a : B) (k : Bool) : B :=
  sqrtNonnegR a k

/-! ## Checked Operations -/

def add (a b : B) : B := addR a b (band a.ok b.ok)
def neg (a : B) : B := negR a a.ok
def sub (a b : B) : B := subR a b (band a.ok b.ok)

/-- Raw square `x²` via endpoint bounds `[max(0, |m| - r)², (|m| + r)²]`, exact `0` at `0`. -/
def sqR (a : B) (k : Bool) : B :=
  let loAbs := Nat.sub (am a) a.R
  let hiAbs := Nat.add (am a) a.R
  bsel (Nat.beq hiAbs 0)
    ⟨cO, 0, k⟩
    (fromNonnegBounds
      (Nat.shiftRight (Nat.mul loAbs loAbs) 96)
      (Nat.add (Nat.shiftRight (Nat.mul hiAbs hiAbs) 96) 1)
      k)

/-- Raw product `x * y` for nonnegative balls (`cO + R ≤ M`), exact `0` when either factor is `0`. -/
def mulNonnegR (a b : B) (k : Bool) : B :=
  let loA := loNat a
  let hiA := hiNat a
  let loB := loNat b
  let hiB := hiNat b
  bsel (bor (Nat.beq hiA 0) (Nat.beq hiB 0))
    ⟨cO, 0, k⟩
    (fromNonnegBounds
      (Nat.shiftRight (Nat.mul loA loB) 96)
      (Nat.add (Nat.shiftRight (Nat.mul hiA hiB) 96) 1)
      k)

def isNonnegRaw (a : B) : Bool :=
  bsel (Nat.blt a.M (Nat.add cO a.R)) false true

def mul (a b : B) : B :=
  let k := band a.ok b.ok
  bsel (band (isNonnegRaw a) (isNonnegRaw b)) (mulNonnegR a b k) (mulR a b k)

def sq (a : B) : B := sqR a a.ok
def inv (a : B) : B := invR a (band a.ok (invV a))
def div (a b : B) : B := mul a (inv b)
def hull (a b : B) : B := hullR a b (band a.ok b.ok)
def max (a b : B) : B := maxR a b (band a.ok b.ok)
def min (a b : B) : B := minR a b (band a.ok b.ok)
def sqrtNonneg (a : B) : B := sqrtNonnegR a (band a.ok (sqrtNonnegV a))
def sqrt (a : B) : B := sqrtR a (band a.ok (sqrtV a))

/-- Exact `5`. -/
def five : B := ⟨Nat.add cO (Nat.mul 5 cS), 0, true⟩

/-- Exact `6`. -/
def six : B := ⟨Nat.add cO (Nat.mul 6 cS), 0, true⟩

/-- Exact `8`. -/
def eight : B := ⟨Nat.add cO (Nat.shiftLeft cS 3), 0, true⟩

/-- Raw intersection of two enclosures of the same real number `x`. -/
def interR (a b : B) (k : Bool) : B :=
  fromShifted
    (natMax (Nat.add a.M b.R) (Nat.add b.M a.R))
    (natMin (Nat.add a.M a.R) (Nat.add b.M b.R))
    (Nat.add a.R b.R)
    k

/-- Checked intersection of two enclosures of the same real `x`. -/
def inter (a b : B) : B := interR a b (band a.ok b.ok)

/-- Optional intersection: tightens `a` with `b` when `b.ok = true`, otherwise keeps `a`. -/
def interOpt (a b : B) : B := bsel b.ok (interR a b a.ok) a

/-- Exact radius-0 upper bound `|m| + r` on `|x|` for all `x ∈ a`. -/
def absMax (a : B) : B := ⟨Nat.add cO (Nat.add (am a) a.R), 0, a.ok⟩

/-- Exact radius-0 upper endpoint ball `m + r` (valid when `a.ok = true`). -/
def upperBall (a : B) : B := ⟨Nat.add a.M a.R, 0, a.ok⟩

/-- Lower endpoint ball `m - r` (radius `0` whenever `a.M ≥ a.R`, residual folded otherwise). -/
def lowerBall (a : B) : B := ⟨Nat.sub a.M a.R, Nat.sub a.R a.M, a.ok⟩

/-- Exact radius-0 `[0, 1]`-clamped lower endpoint `min(1, max(0, m - r))` for `x ∈ a ∩ [0, 1]`. -/
def lower01 (a : B) : B := ⟨Nat.add cO (natMin cS (loNat a)), 0, a.ok⟩

/-- Exact radius-0 `[0, 1]`-clamped upper endpoint `min(1, max(0, m + r))` for `x ∈ a ∩ [0, 1]`. -/
def upper01 (a : B) : B := ⟨Nat.add cO (natMin cS (hiNat a)), 0, a.ok⟩

/-- Exact equality of two radius-0 valid balls (`a = b` as exact singletons). -/
def exactEq (a b : B) : Bool :=
  band (band a.ok b.ok) (band (band (Nat.beq a.R 0) (Nat.beq b.R 0)) (Nat.beq a.M b.M))

/-- Exact radius-0 midpoint `⌊(a.M + b.M) / 2⌋`: `lbOf (midPt a b) = ubOf (midPt a b)`,
guaranteeing zero gap between `[lbOf a, ubOf m]` and `[lbOf m, ubOf b]` on any split,
and exact `(a + b) / 2` for dyadics with denominator `2^e` (`e < 96`). -/
def midPt (a b : B) : B :=
  ⟨Nat.shiftRight (Nat.add a.M b.M) 1, 0, band a.ok b.ok⟩

/-- Enclosure of `Real.pi` from Mathlib's 20-digit bounds `3.14159265358979323846 < π < ...47`. -/
def pi : B :=
  hull
    (ofRat 314159265358979323846 100000000000000000000)
    (ofRat 314159265358979323847 100000000000000000000)

/-- Enclosure of `√π`. -/
def sqrtPi : B := sqrt pi

/-- Pre-evaluated `B` literals equal to `pi` and `sqrtPi` (verified by `decide +kernel`). -/
def fastPi     : B := ⟨6277101735386680763835789423456569029414586529694743167930, 396140816, true⟩
def fastSqrtPi : B := ⟨6277101735386680763835789423348094677850931320519514128480, 111749262, true⟩

theorem fastPi_eq     : fastPi = pi         := by decide +kernel
theorem fastSqrtPi_eq : fastSqrtPi = sqrtPi := by decide +kernel

/-- Lambda-free top-level strict `Nat` identity: reduces `n` to a GMP `nat_lit` once without `fvar`s. -/
def normNat : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.succ m

/-- Lambda-free top-level strict `B` identity (`normB a = a` by `cases a; simp [normB]`). -/
def normB (a : B) : B :=
  ⟨normNat a.M, normNat a.R, a.ok⟩

/-- Force Lean's call-by-name kernel WHNF to reduce `n : Nat` once to an atomic GMP `nat_lit`
before passing it to `k`, preventing exponential DAG re-evaluation across loops and projections!
Mathematically `withNat n k = k n` by `cases n <;> rfl`. -/
def withNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

/-- Force strict call-by-value WHNF reduction of `a : B` (`M`, `R`, `ok`) once before passing to `k`.
Mathematically `withStrict a k = k a` by `rcases a with ⟨_ | m, _ | r, _ | _⟩ <;> rfl`. -/
def withStrict {α : Type} (a : B) (k : B → α) : α :=
  match a with
  | ⟨m0, r0, true⟩  => withNat m0 fun m => withNat r0 fun r => k ⟨m, r, true⟩
  | ⟨m0, r0, false⟩ => withNat m0 fun m => withNat r0 fun r => k ⟨m, r, false⟩

/-- Force strict call-by-value WHNF reduction of a pair `(a, b) : B × B` before passing to `k`. -/
def withStrict2 {α : Type} (ab : B × B) (k : B → B → α) : α :=
  match ab with
  | (a0, b0) =>
    withStrict a0 fun a =>
    withStrict b0 fun b =>
    k a b

/-! ## Certified Comparisons -/

/-- `0 < x` for all `x ∈ a` (`a.ok` and `cO + R < M`). -/
def pos (a : B) : Bool := band a.ok (Nat.blt (Nat.add cO a.R) a.M)

/-- `0 ≤ x` for all `x ∈ a` (`a.ok` and `cO + R ≤ M`). -/
def nonneg (a : B) : Bool := band a.ok (bsel (Nat.blt a.M (Nat.add cO a.R)) false true)

/-- `x < y` for all `x ∈ a, y ∈ b` (`a.ok`, `b.ok`, and `a.M + a.R + b.R < b.M`). -/
def lt (a b : B) : Bool := band (band a.ok b.ok) (Nat.blt (Nat.add a.M (Nat.add a.R b.R)) b.M)

/-- `x ≤ y` for all `x ∈ a, y ∈ b` (`a.ok`, `b.ok`, and `a.M + a.R + b.R ≤ b.M`). -/
def le (a b : B) : Bool :=
  band (band a.ok b.ok) (bsel (Nat.blt b.M (Nat.add a.M (Nat.add a.R b.R))) false true)

/-- `x < 0` for all `x ∈ a`. -/
def negPred (a : B) : Bool := lt a zero

/-- `x ≤ 0` for all `x ∈ a`. -/
def nonpos (a : B) : Bool := le a zero

end B

end YuHalf.Cert

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-!
# The tuple formulas of the pair certificate ((M) Sec. 9.7.1; `induction.py`, functions `NMR` and `pair`)

This file imports only core Lean (no Mathlib), so that a kernel checker can evaluate exactly these definitions
over its own number type.

All formulas are written once, generically over an `Arith α` (constants, `+`, unary `-`, `*`, inverse, square
root, square). They are instantiated

* at `ℝ` (`QStab.Sec9.realArith` in `QStab/Stage2/PairReduction.lean`): this gives the real functions
  `Z₁, E₁, Z₂, E₂, Y₃, E₃` of (M) (9.26)-(9.28), whose positivity on three closed boxes is the pair certificate
  (`QStab.Sec9.PairBoxCert`), and
* by a certificate checker at an interval/jet type.

The definitions mirror `induction.py` (lines 74-185 of `refs/check/programs/induction.py`) operation by operation,
including the grouping of products and sums (Python evaluates `a*b*c` as `(a*b)*c`), so that the interval enclosures
of a checker built on them reproduce those of the verified program. Subtraction is `a + (-b)` and division is
`a * b⁻¹`, as in the Python classes `Jet` and `Tup`.

Soundness of a checker built on these definitions is a "structural induction": if a relation `R : ℝ → β → Prop`
(e.g. "the real number lies in the interval") is preserved by every operation of `Arith`, then it is preserved by
`NMR`, `pair1`, `pair2`, `pair3` (one unfolding of the definitions).

Notation: (M) = `refs/M/qstability_below_one_v6.txt`.
-/

namespace QStab.Sec9

/-- The arithmetic used by the tuple formulas. `ofRat n d` denotes the rational number `n / d`. -/
structure Arith (α : Type) where
  /-- the rational constant `n / d` -/
  ofRat : Int → Nat → α
  /-- addition -/
  add : α → α → α
  /-- negation -/
  neg : α → α
  /-- multiplication -/
  mul : α → α → α
  /-- inverse -/
  inv : α → α
  /-- square root -/
  sqrt : α → α
  /-- square (`**2` in `induction.py`) -/
  sq : α → α

namespace Arith

variable {α : Type} (A : Arith α)

/-- `a - b = a + (-b)` (as `__sub__` in `induction.py`). -/
def sub (a b : α) : α := A.add a (A.neg b)

/-- `a / b = a * b⁻¹` (as `__truediv__` in `induction.py`). -/
def div (a b : α) : α := A.mul a (A.inv b)

/-- The integer constant `n`. -/
def ofInt (n : Int) : α := A.ofRat n 1

/-- `L_G = 0.654` ((M) (9.3)). -/
def LG : α := A.ofRat 327 500

/-- `U_G = -0.24` ((M) (9.3)). -/
def UG : α := A.ofRat (-6) 25

/-- `V_G = 0.113` ((M) (9.3)). -/
def VG : α := A.ofRat 113 1000

/-- `g₀ = 2 L_G = 1.308` ((M) (9.3)). -/
def g0 : α := A.ofRat 327 250

/-- `g₀² = 106929/62500` (computed exactly, as `g0*g0` on `Fraction`s in `induction.py`). -/
def g0sq : α := A.ofRat 106929 62500

/-- `2 V_G = 113/500` (the `Fraction` `2*VG` in `induction.py`). -/
def twoVG : α := A.ofRat 113 500

/-- `4 L_G = 327/125` (the `Fraction` `4*LG` in `induction.py`). -/
def fourLG : α := A.ofRat 327 125

end Arith

/-- A divided-difference tuple on three nodes `a₀, a₁, a₂` ((M) l. 2599-2615): values and divided differences of a
function on all nonempty subsets of the nodes, indexed `0, 1, 2, 01, 02, 12, 012` (the list `Tup.v` of
`induction.py`). -/
structure Tup (α : Type) where
  /-- `F(a₀)` -/
  t0 : α
  /-- `F(a₁)` -/
  t1 : α
  /-- `F(a₂)` -/
  t2 : α
  /-- `F[a₀, a₁]` -/
  t01 : α
  /-- `F[a₀, a₂]` -/
  t02 : α
  /-- `F[a₁, a₂]` -/
  t12 : α
  /-- `F[a₀, a₁, a₂]` -/
  t012 : α

namespace Tup

variable {α : Type} (A : Arith α)

/-- The tuple of a constant function: `(x, x, x; 0, 0, 0; 0)`. -/
def const (x : α) : Tup α :=
  ⟨x, x, x, A.ofInt 0, A.ofInt 0, A.ofInt 0, A.ofInt 0⟩

/-- Tuples of sums are sums. -/
def add (a b : Tup α) : Tup α :=
  ⟨A.add a.t0 b.t0, A.add a.t1 b.t1, A.add a.t2 b.t2, A.add a.t01 b.t01, A.add a.t02 b.t02,
    A.add a.t12 b.t12, A.add a.t012 b.t012⟩

/-- Componentwise negation. -/
def neg (a : Tup α) : Tup α :=
  ⟨A.neg a.t0, A.neg a.t1, A.neg a.t2, A.neg a.t01, A.neg a.t02, A.neg a.t12, A.neg a.t012⟩

/-- Leibniz rule ((M) l. 2603-2604): `(ab)_p = a_p b_p`, `(ab)_{pq} = a_p b_{pq} + a_{pq} b_q`,
`(ab)_{012} = a₀ b₀₁₂ + a₀₁ b₁₂ + a₀₁₂ b₂`. -/
def mul (a b : Tup α) : Tup α :=
  ⟨A.mul a.t0 b.t0, A.mul a.t1 b.t1, A.mul a.t2 b.t2,
    A.add (A.mul a.t0 b.t01) (A.mul a.t01 b.t1),
    A.add (A.mul a.t0 b.t02) (A.mul a.t02 b.t2),
    A.add (A.mul a.t1 b.t12) (A.mul a.t12 b.t2),
    A.add (A.add (A.mul a.t0 b.t012) (A.mul a.t01 b.t12)) (A.mul a.t012 b.t2)⟩

/-- Inverse rule ((M) l. 2605-2609): `(c⁻¹)_{pq} = -c_{pq} (c⁻¹)_p (c⁻¹)_q`,
`(c⁻¹)₀₁₂ = -(c⁻¹)₀ (c₀₁ (c⁻¹)₁₂ + c₀₁₂ (c⁻¹)₂)`. -/
def inv (c : Tup α) : Tup α :=
  let v0 := A.inv c.t0
  let v1 := A.inv c.t1
  let v2 := A.inv c.t2
  let v12 := A.mul (A.mul (A.neg c.t12) v1) v2
  ⟨v0, v1, v2, A.mul (A.mul (A.neg c.t01) v0) v1, A.mul (A.mul (A.neg c.t02) v0) v2, v12,
    A.mul (A.neg v0) (A.add (A.mul c.t01 v12) (A.mul c.t012 v2))⟩

/-- Square-root rule ((M) l. 2610-2613): `(√c)_{pq} = c_{pq} / ((√c)_p + (√c)_q)`,
`(√c)₀₁₂ = (c₀₁₂ - (√c)₀₁ (√c)₁₂) / ((√c)₀ + (√c)₂)`. -/
def sqrt (c : Tup α) : Tup α :=
  let v0 := A.sqrt c.t0
  let v1 := A.sqrt c.t1
  let v2 := A.sqrt c.t2
  let v01 := A.div c.t01 (A.add v0 v1)
  let v12 := A.div c.t12 (A.add v1 v2)
  ⟨v0, v1, v2, v01, A.div c.t02 (A.add v0 v2), v12,
    A.div (A.sub c.t012 (A.mul v01 v12)) (A.add v0 v2)⟩

end Tup

/-- The tuple arithmetic over an arithmetic `A` (constants are constant tuples, as `T(x)` in `induction.py`). -/
def tupArith {α : Type} (A : Arith α) : Arith (Tup α) where
  ofRat n d := Tup.const A (A.ofRat n d)
  add := Tup.add A
  neg := Tup.neg A
  mul := Tup.mul A
  inv := Tup.inv A
  sqrt := Tup.sqrt A
  sq a := Tup.mul A a a

/-- Which of the three functions of (M) Lemma 9.2(d) to compute. -/
inductive Which where
  | N
  | M
  | R

/-- The functions `N`, `M`, `R` of (M) (9.5)-(9.7), l. 2236-2244 (`NMR` in `induction.py`, l. 128-139):
with `c = √(1 - y²)`, `h = 2yc`, `λ = L_G + U_G h + V_G h²`, `η = 1/(1 + hλ)`, `a = 1 - y/(1+c)`,
`N = 2a(y + cλ)η`, `R = 2ca(c + yλ)η`,
`M = η(-2 + 2L_G y/(1+c) - 4c²(U_G + 2V_G yc) + 2(y + cλ)/(1+c) + 4L_G cλ)`.
Generic over the arithmetic, so that it applies both to scalars and to tuples. -/
def NMR {β : Type} (B : Arith β) (y : β) (which : Which) : β :=
  let one := B.ofInt 1
  let two := B.ofInt 2
  let c := B.sqrt (B.sub one (B.mul y y))
  let h := B.mul (B.mul two y) c
  let la := B.add (B.add B.LG (B.mul B.UG h)) (B.mul (B.mul B.VG h) h)
  let eta := B.inv (B.add one (B.mul h la))
  let a := B.sub one (B.div y (B.add one c))
  match which with
  | .N => B.mul (B.mul (B.mul two a) (B.add y (B.mul c la))) eta
  | .R => B.mul (B.mul (B.mul (B.mul two c) a) (B.add c (B.mul y la))) eta
  | .M =>
    B.mul eta
      (B.add
        (B.add
          (B.sub
            (B.add (B.ofInt (-2)) (B.div (B.mul B.g0 y) (B.add one c)))
            (B.mul (B.mul (B.mul (B.ofInt 4) c) c) (B.add B.UG (B.mul (B.mul B.twoVG y) c))))
          (B.div (B.mul two (B.add y (B.mul c la))) (B.add one c)))
        (B.mul (B.mul B.fourLG c) la))

section Pair

variable {α : Type} (A : Arith α)

/-- The tuple of `b ↦ √b` on the nodes `(u², w², 1)` ((M) (9.25), l. 2621-2626):
`(u, w, 1; 1/(u+w), 1/(1+u), 1/(1+w); -1/((u+w)(1+w)(1+u)))`. -/
def sqrtTup (u w : α) : Tup α :=
  let one := A.ofInt 1
  ⟨u, w, one, A.div one (A.add u w), A.div one (A.add one u), A.div one (A.add one w),
    A.div (A.ofInt (-1)) (A.mul (A.mul (A.add u w) (A.add one w)) (A.add one u))⟩

/-- The tuple of `b ↦ b` on the nodes `(u², w², 1)`: `(u², w², 1; 1, 1, 1; 0)`. -/
def idTup (u w : α) : Tup α :=
  let one := A.ofInt 1
  ⟨A.mul u u, A.mul w w, one, one, one, one, A.ofInt 0⟩

/-- The two-node tuple of `y ↦ y` on the nodes `(y₀, y₁, y₁)` used in Case 3: `(y₀, y₁, y₁; 1, 1, 1; 0)`. -/
def idTup2 (y0 y1 : α) : Tup α :=
  let one := A.ofInt 1
  ⟨y0, y1, y1, one, one, one, A.ofInt 0⟩

/-- `s² = 4δ(1 - δ)` ((M) (9.24)). -/
def s2of (d : α) : α := A.mul (A.mul (A.ofInt 4) d) (A.sub (A.ofInt 1) d)

/-- `w⋆ = √(u² + δω)` and `t⋆ = √(1 - δω)`, `ω = 1 - u²` ((M) (9.24), l. 2594-2597). -/
def wstar (u d : α) : α := A.sqrt (A.add (A.mul u u) (A.mul d (A.sub (A.ofInt 1) (A.mul u u))))

/-- `t⋆ = √(1 - δω)`, `ω = 1 - u²` ((M) (9.24)). -/
def tstar (u d : α) : α := A.sqrt (A.sub (A.ofInt 1) (A.mul d (A.sub (A.ofInt 1) (A.mul u u))))

/-- Case 1 of (M) Sec. 9.7.1 (l. 2628-2652): `(Z₁, E₁)` at `(u, v, δ)`, for the pairs `p₀ = v²u²`, `p₁ = v²`.
The tuple of `φ(b) = b^{3/2} M(v√b)` on `(u², i², 1)` is `b · y⁽ⁱ⁾ · M(v y⁽ⁱ⁾)`;
`Z₁ = (φ[u², w⋆², 1] + φ[u², t⋆², 1])/8`, `F₁ = φ[u², 1]`,
`Σ₁ = α(g₀ - vM(v)) + (1-α)u²(g₀ - vuM(vu))`, `E₁ = Z₁Σ₁ + Λs²vω²Z₁² - (μ/g₀²)vF₁²` ((9.26)). -/
def pair1 (al la mu u v d : α) : α × α :=
  let TA := tupArith A
  let one := A.ofInt 1
  let s2 := s2of A d
  let omega := A.sub one (A.mul u u)
  let phiTup := fun w : α =>
    TA.mul (TA.mul (idTup A u w) (sqrtTup A u w)) (NMR TA (TA.mul (sqrtTup A u w) (Tup.const A v)) .M)
  let va := phiTup (wstar A u d)
  let vb := phiTup (tstar A u d)
  let Z := A.div (A.add va.t012 vb.t012) (A.ofInt 8)
  let Fv := va.t02
  let sig := A.add (A.mul al (A.sub A.g0 (A.mul v (NMR A v .M))))
    (A.mul (A.mul (A.mul (A.sub one al) u) u) (A.sub A.g0 (A.mul (A.mul v u) (NMR A (A.mul v u) .M))))
  let E := A.sub
    (A.add (A.mul Z sig) (A.mul (A.mul (A.mul (A.mul (A.mul (A.mul la s2) v) omega) omega) Z) Z))
    (A.div (A.mul (A.mul (A.mul mu v) Fv) Fv) A.g0sq)
  (Z, E)

/-- Case 2 of (M) Sec. 9.7.1 (l. 2654-2670): `(Z₂, E₂)` at `(u, v, δ)`, for the pairs `p₀ = 1 - v²`,
`p₁ = 1 - v²u²`. The tuple of `χ(b) = √b R(v√b)` is `y⁽ⁱ⁾ · R(v y⁽ⁱ⁾)`;
`Z₂ = -(χ[u², w⋆², 1] + χ[u², t⋆², 1])/8`, `F₂ = χ[u², 1]`, `Σ₂ = αuR(vu) + (1-α)R(v)`,
`E₂ = Z₂(Σ₂ + Λs²ω²Z₂) - μ(v + F₂/g₀)²` ((9.27)). -/
def pair2 (al la mu u v d : α) : α × α :=
  let TA := tupArith A
  let one := A.ofInt 1
  let s2 := s2of A d
  let omega := A.sub one (A.mul u u)
  let chiTup := fun w : α =>
    TA.mul (sqrtTup A u w) (NMR TA (TA.mul (sqrtTup A u w) (Tup.const A v)) .R)
  let va := chiTup (wstar A u d)
  let vb := chiTup (tstar A u d)
  let Z := A.div (A.neg (A.add va.t012 vb.t012)) (A.ofInt 8)
  let Fv := va.t02
  let sig := A.add (A.mul (A.mul al u) (NMR A (A.mul v u) .R)) (A.mul (A.sub one al) (NMR A v .R))
  let E := A.sub (A.mul Z (A.add sig (A.mul (A.mul (A.mul (A.mul la s2) omega) omega) Z)))
    (A.mul mu (A.sq (A.add v (A.div Fv A.g0))))
  (Z, E)

/-- Case 3 of (M) Sec. 9.7.1 (l. 2672-2698): `(Y₃, E₃)` at `(l, u, δ)`, for the pairs `p₀ = l²`, `p₁ = 1 - u²`.
With `z = 1 - l² - u²`, `l' = √(l² + δz)`, `u' = √(u² + δz)`,
`P = N(l') + l² N[l, l']/(l + l')`, `Q₃ = R(u') + u R[u, u']`, `Y₃ = P + Q₃/(u + u')`,
`K = Y₃/(8(1-δ)z)`, `Θ = 1 - (uR(u) - l²N(l))/(g₀z)`, `S = αuR(u) + (1-α)l²N(l)`,
`E₃ = K(S + Λs²z²K) - μΘ²` ((9.28)). -/
def pair3 (al la mu l u d : α) : α × α :=
  let TA := tupArith A
  let one := A.ofInt 1
  let s2 := s2of A d
  let z := A.sub (A.sub one (A.mul l l)) (A.mul u u)
  let lp := A.sqrt (A.add (A.mul l l) (A.mul d z))
  let up := A.sqrt (A.add (A.mul u u) (A.mul d z))
  let nt := NMR TA (idTup2 A l lp) .N
  let rt := NMR TA (idTup2 A u up) .R
  let P := A.add nt.t1 (A.div (A.mul (A.mul l l) nt.t01) (A.add l lp))
  let QQ := A.add rt.t1 (A.mul u rt.t01)
  let Y := A.add P (A.div QQ (A.add u up))
  let K := A.div Y (A.mul (A.mul (A.ofInt 8) (A.sub one d)) z)
  let theta := A.sub one (A.div (A.sub (A.mul u rt.t0) (A.mul (A.mul l l) nt.t0)) (A.mul A.g0 z))
  let S := A.add (A.mul (A.mul al u) rt.t0) (A.mul (A.mul (A.mul (A.sub one al) l) l) nt.t0)
  let E := A.sub (A.mul K (A.add S (A.mul (A.mul (A.mul (A.mul la s2) z) z) K)))
    (A.mul (A.mul mu theta) theta)
  (Y, E)

end Pair

end QStab.Sec9


