-- Prove2me | Definitions.hex_ad.hex_2c.Def_YuQ9_SpecLite
-- name    : YuQ9_SpecLite
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T01:33:14.634483+00:00
-- url     : https://prove2.me/theorems/ad2c2d8a-5911-5d40-a316-3274a7315976
-- title:
--   YuQ9.Spec: the q=9 specification vocabulary (trimmed upstream file)
-- statement:
--   Upstream browse/YuQ9/Spec.lean verbatim, 249 lines, with its nine targeted Mathlib imports unchanged and no platform-card imports at all. The published card Definitions.Def_YuQ9_E798 carries the same namespace but bundles four upstream files (Spec, HC, Base97, SectionLaw) into 113 KB and additionally imports Definitions.Def_YuQ9_E797. That size is what makes it incompatible with the QStab certificate closure: the pair Def_QStab_Spec + Def_YuQ9_E798 fails to assemble on the platform and is reported as `unknown namespace YuQ9.Spec` plus `Unknown identifier True`. This trimmed card supplies the same namespace at a fraction of the closure cost.

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# YuQ9: Specification (Trusted Statement File)

Standalone formal statements of **Lei Yu's symmetric `q`-stability conjecture**
(Conjecture 1.4, *Ann. Appl. Probab.* **36** (2026), no. 6, 4842--4880) across the entire
correlation interval `ρ ∈ [-1, 1]`, for all finite dimensions `N ≥ 0`, for both balanced Boolean
(`{-1, 1}`-valued) and balanced bounded (`[-1, 1]`-valued) functions on the discrete cube
`{-1, 1}^N`, and across the full exponent range **`q ∈ [1/2, 9]`** (including the `q → 1`
Shannon-entropy limit, i.e., balanced Courtade--Kumar, and strict dictator-only equality cases):

* **Stage H0 (Intermediate exponents `q ∈ [1/2, 2]` and Balanced Courtade--Kumar `q = 1`):**
  Obtained directly from the already-formalized `q = 1/2` theorem (`YuHalf`) together with the
  exponential Descartes rule of signs and convex-hull extremality.
* **Stage H1 (Endpoint `q = 9`):**
  `E[F_9(T_ρ f)] ≤ F_9(|ρ|)` for all `ρ ∈ [-1, 1]`, where
  `F_9(t) = 36 t^2 + 126 t^4 + 84 t^6 + 9 t^8 = 256 S_9(t) - 1`, with equality for `0 < |ρ| < 1`
  if and only if `f` is a signed dictator.
* **Stage H2 (Full `q ∈ [2, 9]` and `q ∈ [1, 9]` Conjecture 1.4):**
  `E[S_q(T_ρ f)] ≤ S_q(|ρ|)` for every `q ∈ [1, 9]` and `ρ ∈ [-1, 1]`, where
  `S_q(t) = ((1 + t)/2)^q + ((1 - t)/2)^q`, with equality for `1 < q ≤ 9` and `0 < |ρ| < 1`
  if and only if `f` is a signed dictator.

This file imports only Mathlib modules and contains only plain definitions, `Prop` statements of
the headlines, and self-contained sanity `example`s. Every headline theorem proved in
`YuQ9/Headline.lean` has a type that is literally one of the `Prop` definitions below.

## The Model

* A point of the cube `{-1, 1}^N` is `x : Fin N → Bool`, with `true` read as `+1` and `false` as
  `-1`; every dimension `N ≥ 0` is included.
* The uniform expectation is `expect f = 2^{-N} Σ_x f(x)`.
* `f` is *balanced* if `Σ_x f(x) = 0` (equivalently `expect f = 0`), *Boolean* if `f(x) ∈ {1, -1}`
  for all `x`, and *bounded* if `|f(x)| ≤ 1` for all `x`.
* `f` is a *dictator* (including anti-dictators) if `f = x_i` or `f = -x_i` for some coordinate
  `i : Fin N`.
* `noiseOp ρ f` is the Bonami--Beckner noise operator `T_ρ f`, defined directly via its product
  transition kernel: each coordinate agrees independently with weight `(1 + ρ)/2` and flips with
  weight `(1 - ρ)/2`.
* `Sq q t = ((1 + t) / 2) ^ q + ((1 - t) / 2) ^ q`, `F9 t = 36 t^2 + 126 t^4 + 84 t^6 + 9 t^8`,
  and `h2 p = -(p * log p + (1 - p) * log (1 - p))` (natural-logarithm binary entropy, with
  Mathlib's standard `Real.log 0 = 0` giving `h2 0 = h2 1 = 0`).
-/

namespace YuQ9.Spec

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

/-! ## Symmetric `q`-Stability Functionals `Sq`, `F9`, and Binary Entropy `h2` -/

/-- Symmetric `q`-stability potential `S_q(t) = ((1 + t)/2)^q + ((1 - t)/2)^q`. -/
noncomputable def Sq (q t : ℝ) : ℝ :=
  ((1 + t) / 2) ^ q + ((1 - t) / 2) ^ q

/-- Exact shifted polynomial potential at `q = 9`: `F_9(t) = 36 t^2 + 126 t^4 + 84 t^6 + 9 t^8 = 256 S_9(t) - 1`. -/
def F9 (t : ℝ) : ℝ :=
  36 * t ^ 2 + 126 * t ^ 4 + 84 * t ^ 6 + 9 * t ^ 8

/-- Natural-logarithm binary entropy `h_2(p) = -p ln p - (1 - p) ln(1 - p)` (with `0 · ln 0 = 0`). -/
noncomputable def h2 (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-! ## Stage H0: Balanced Courtade–Kumar (`q = 1`) and `q ∈ [1/2, 2]` (All `ρ ∈ [-1, 1]`) -/

/-- **H0a (Balanced Courtade–Kumar, bounded):** For every `N ≥ 0`, every balanced bounded
`f : {-1,1}^N → [-1,1]`, and every `ρ ∈ [-1, 1]`, `E[h_2((1 + T_ρ f)/2)] ≥ h_2((1 + |ρ|)/2)`. -/
def YuBalancedCKBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 →
      h2 ((1 + |ρ|) / 2) ≤ expect (fun x => h2 ((1 + noiseOp ρ f x) / 2))

/-- **H0b (Balanced Courtade–Kumar equality cases):** For `0 < |ρ| < 1`, equality holds iff `f` is a dictator. -/
def YuBalancedCKBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
      (expect (fun x => h2 ((1 + noiseOp ρ f x) / 2)) = h2 ((1 + |ρ|) / 2) ↔ IsDictator f)

/-- **H0c (`q ∈ [1/2, 1]` bounded inequality):** For `1/2 ≤ q ≤ 1` and `|ρ| ≤ 1`,
`S_q(|ρ|) ≤ E[S_q(T_ρ f)]`. -/
def YuQHalfToOneBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 → 1 / 2 ≤ q → q ≤ 1 →
      Sq q |ρ| ≤ expect (fun x => Sq q (noiseOp ρ f x))

/-- **H0d (`q ∈ [1/2, 1)` bounded equality cases):** For `1/2 ≤ q < 1` and `0 < |ρ| < 1`,
equality holds iff `f` is a dictator. -/
def YuQHalfToOneBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 → 1 / 2 ≤ q → q < 1 →
      (expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| ↔ IsDictator f)

/-- **H0e (`q ∈ [1, 2]` bounded inequality):** For `1 ≤ q ≤ 2` and `|ρ| ≤ 1`,
`E[S_q(T_ρ f)] ≤ S_q(|ρ|)`. -/
def YuQOneToTwoBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 → 1 ≤ q → q ≤ 2 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|

/-- **H0f (`q ∈ (1, 2]` bounded equality cases):** For `1 < q ≤ 2` and `0 < |ρ| < 1`,
equality holds iff `f` is a dictator. -/
def YuQOneToTwoBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 → 1 < q → q ≤ 2 →
      (expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| ↔ IsDictator f)

/-! ## Stage H1: Endpoint `q = 9` Across All `ρ ∈ [-1, 1]` -/

/-- **H1a (`q = 9` Boolean inequality):** For all `N ≥ 0`, balanced Boolean `f`, and `|ρ| ≤ 1`,
`E[F_9(T_ρ f)] ≤ F_9(|ρ|)`. -/
def YuQ9AtNineBoolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → |ρ| ≤ 1 →
      expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 |ρ|

/-- **H1b (`q = 9` bounded inequality):** For all `N ≥ 0`, balanced bounded `f`, and `|ρ| ≤ 1`,
`E[F_9(T_ρ f)] ≤ F_9(|ρ|)`. -/
def YuQ9AtNineBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 →
      expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 |ρ|

/-- **H1c (`q = 9` bounded equality cases):** For `0 < |ρ| < 1`, equality holds iff `f` is a dictator. -/
def YuQ9AtNineBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
      (expect (fun x => F9 (noiseOp ρ f x)) = F9 |ρ| ↔ IsDictator f)

/-! ## Stage H2: Full Lei Yu Conjecture 1.4 Across `q ∈ [2, 9]` and `q ∈ [1, 9]`, All `ρ ∈ [-1, 1]` -/

/-- **H2a (Theorem 1.1: `q ∈ [2, 9]`, Boolean):** `E[S_q(T_ρ f)] ≤ S_q(|ρ|)`. -/
def YuQ9Interval29Boolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBoolean f → |ρ| ≤ 1 → 2 ≤ q → q ≤ 9 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|

/-- **H2b (Corollary 1.2: `q ∈ [1, 9]`, Boolean):** `E[S_q(T_ρ f)] ≤ S_q(|ρ|)`. -/
def YuQ9Interval19Boolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBoolean f → |ρ| ≤ 1 → 1 ≤ q → q ≤ 9 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|

/-- **H2c (`q ∈ [1, 9]`, bounded lift):** `E[S_q(T_ρ f)] ≤ S_q(|ρ|)` for all balanced `[-1, 1]`-valued `f`. -/
def YuQ9Interval19Bounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 → 1 ≤ q → q ≤ 9 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|

/-- **H2d (`q ∈ (1, 9]` bounded equality cases):** For `1 < q ≤ 9` and `0 < |ρ| < 1`,
`E[S_q(T_ρ f)] = S_q(|ρ|) ↔ IsDictator f`. -/
def YuQ9Interval19BoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 → 1 < q → q ≤ 9 →
      (expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| ↔ IsDictator f)

/-! ## Non-Vacuity & Edge-Case Sanity Checks (more in `YuQ9/SpecSanity.lean`) -/

/-- Special values of `F9` and `h2`. -/
example : F9 0 = 0 ∧ F9 1 = 255 ∧ F9 (-1) = 255 ∧ h2 0 = 0 ∧ h2 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [F9, h2]

/-- `h2 (1/2) = Real.log 2`. -/
example : h2 (1 / 2) = Real.log 2 := by
  unfold h2
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, one_div, Real.log_inv]
  ring

/-- Dimension `N = 0` edge case: any balanced function on `Fin 0 → Bool` is identically `0`,
hence is bounded, is neither Boolean nor a dictator, and satisfies `E[F9(T_1 f)] = 0 < 255 = F9 |1|`. -/
example (f : (Fin 0 → Bool) → ℝ) (hf : IsBalanced f) :
    IsBounded f ∧ ¬ IsBoolean f ∧ ¬ IsDictator f ∧ expect (fun x => F9 (noiseOp 1 f x)) < F9 |1| := by
  have huniv : ∀ x : Fin 0 → Bool, (Finset.univ : Finset (Fin 0 → Bool)) = {x} := by
    intro x; ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact i.elim0
  have h0 : ∀ x : Fin 0 → Bool, f x = 0 := by
    intro x
    have h := hf
    rwa [IsBalanced, huniv x, Finset.sum_singleton] at h
  refine ⟨fun x => by rw [h0 x]; norm_num, ?_, fun ⟨i, _⟩ => i.elim0, ?_⟩
  · intro hB
    rcases hB Fin.elim0 with h | h <;> rw [h0] at h <;> norm_num at h
  · rw [expect, huniv Fin.elim0, Finset.sum_singleton]
    norm_num [noiseOp, h0, F9]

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

end YuQ9.Spec


