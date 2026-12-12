-- Prove2me | Definitions.hex_98.hex_c9.Def_QStab_Spec
-- name    : QStab_Spec
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-12T01:19:35.202539+00:00
-- url     : https://prove2.me/theorems/98c9fca7-41ae-5e86-9078-9609c90afe05

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Mathlib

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


