-- Prove2me | Definitions.hex_c7.hex_6a.Def_SymQStabSpec
-- name    : SymQStabSpec
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-10T00:20:35.150042+00:00
-- url     : https://prove2.me/theorems/c76a2175-cc68-5dd8-8faa-a53ad594ed49
-- statement:
--   The trusted specification of the symmetric q-stability results of Javanmard, Mirrokni and Woodruff (arXiv:2612.11578): the discrete cube model, the Bonami-Beckner noise operator, the half-order deficit D, the symmetric q-stability potential Sq, the exact polynomial potential F9 at q = 9, the binary entropy h2, and the 24 headline propositions of the manuscript (Theorems 1.1, 1.2 and 1.3 and Corollary 3.6, with their equality cases).
-- source:
--   https://arxiv.org/abs/2612.11578

import Mathlib

/-!
# SymQStab: the specification of the symmetric q-stability results

This module is the **trusted statement file** for the mission that formalizes

  A. Javanmard, V. Mirrokni and D. P. Woodruff,
  *A Proof of the Symmetric q-Stability Conjecture for Boolean Functions on [1/2, 9]*,
  arXiv:2612.11578.

It contains **only definitions and the headline propositions**, in the spirit of the manuscript's
trusted specification files (the paper, Appendix L). Every headline proposition is a `Prop`;
the proofs live on the platform as separate theorem cards, and this file is what those cards import.

## The model

* A point of the discrete cube `{-1,1}^N` is `x : Fin N → Bool`, with `true` read as `+1` and
  `false` read as `-1`. Every dimension `N ≥ 0` is allowed.
* The uniform average is `expect f = 2^{-N} Σ_x f x`.
* `f` is **balanced** if `Σ_x f x = 0`, **Boolean** if `f x ∈ {1, -1}` for all `x`, and
  **bounded** if `|f x| ≤ 1` for all `x`.
* Writing `g = (1 + f)/2` identifies a balanced `{-1,1}`-valued `f` with a balanced
  `{0,1}`-valued `g` (`E[g] = 1/2`), and a balanced `[-1,1]`-valued `f` with a balanced
  `[0,1]`-valued `g`.
* The **noise operator** `T_ρ` is the Bonami–Beckner operator, given by its product kernel: each
  coordinate of `y` agrees with the corresponding coordinate of `x` with probability `(1 + ρ)/2`,
  independently. Equivalently `T_ρ χ_S = ρ^{|S|} χ_S` on Walsh characters.
* A **dictator** (including an anti-dictator) is `f = x_i` or `f = -x_i` for some `i : Fin N`.

## The functionals

* `D t = √(1 + √(1 - t²))`. For `|t| ≤ 1` this equals `√((1 + t)/2) + √((1 - t)/2)`, so
  `expect (fun x => D (noiseOp ρ f x)) = E[√(T_ρ g) + √(1 - T_ρ g)]` and `D(|ρ|)` is the value
  attained by a dictator. The half-order deficit is `deficit ρ f = E[D(T_ρ f)] - D(|ρ|)`.
* `Sq q t = ((1 + t)/2)^q + ((1 - t)/2)^q` is the symmetric `q`-stability potential, so
  `expect (fun x => Sq q (noiseOp ρ f x)) = S^{(ρ)}_{q,sym}(g)` and `Sq q |ρ| = d^q + (1-d)^q`
  is the value attained by a dictator.
* `F9 t = 36 t² + 126 t⁴ + 84 t⁶ + 9 t⁸ = 256 · Sq 9 t - 1`: the exact polynomial potential at the
  sharp upper endpoint `q = 9`.
* `h2 p = -(p ln p + (1 - p) ln(1 - p))`: the binary Shannon entropy in natural logarithms, used for
  the balanced Courtade–Kumar inequality (the `q → 1` limit).
-/

namespace SymQStab.Spec

/-! ## The cube, uniform expectation, and function classes -/

/-- The uniform average `E f = 2^{-N} Σ_{x ∈ {-1,1}^N} f(x)` of a real function on the cube. -/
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

/-- `f` is a dictator (or anti-dictator): `f = x_i` or `f = -x_i` for some coordinate
`i : Fin N`, where `x_i = 1` if `x i = true` and `x_i = -1` if `x i = false`. -/
def IsDictator {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∃ i : Fin N, (∀ x, f x = if x i then 1 else -1) ∨ (∀ x, f x = if x i then -1 else 1)

/-! ## The Bonami–Beckner noise operator -/

/-- The Bonami–Beckner noise kernel `∏_i k_ρ(x_i, y_i)`, where `k_ρ(a, b) = (1 + ρ)/2` if
`a = b` and `(1 - ρ)/2` otherwise. For `ρ ∈ [-1, 1]` this is the probability that a
`ρ`-correlated copy of `x` equals `y`. -/
noncomputable def noiseKernel {N : ℕ} (ρ : ℝ) (x y : Fin N → Bool) : ℝ :=
  ∏ i, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2

/-- The Bonami–Beckner noise operator `(T_ρ f)(x) = Σ_y noiseKernel ρ x y · f(y)`. -/
noncomputable def noiseOp {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  ∑ y, noiseKernel ρ x y * f y

/-! ## The half-order functional, the symmetric `q`-stability potential, and entropy -/

/-- `D(t) = √(1 + √(1 - t²))`; for `|t| ≤ 1` it equals `√((1 + t)/2) + √((1 - t)/2)`.
(`Real.sqrt` of a negative number is `0`; in every headline below, the hypotheses guarantee that
both `noiseOp ρ f x` and `|ρ|` lie in `[-1, 1]`.) -/
noncomputable def D (t : ℝ) : ℝ :=
  Real.sqrt (1 + Real.sqrt (1 - t ^ 2))

/-- The half-order noise-stability deficit `Δ_ρ(f) = E[D(T_ρ f)] - D(|ρ|)`. -/
noncomputable def deficit {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) : ℝ :=
  expect (fun x => D (noiseOp ρ f x)) - D |ρ|

/-- The symmetric `q`-stability potential `S_q(t) = ((1 + t)/2)^q + ((1 - t)/2)^q`. -/
noncomputable def Sq (q t : ℝ) : ℝ :=
  ((1 + t) / 2) ^ q + ((1 - t) / 2) ^ q

/-- The exact shifted polynomial potential at `q = 9`:
`F_9(t) = 36 t² + 126 t⁴ + 84 t⁶ + 9 t⁸ = 256 · S_9(t) - 1`. -/
def F9 (t : ℝ) : ℝ :=
  36 * t ^ 2 + 126 * t ^ 4 + 84 * t ^ 6 + 9 * t ^ 8

/-- The natural-logarithm binary entropy `h_2(p) = -(p ln p + (1 - p) ln(1 - p))`
(with `0 · ln 0 = 0`). -/
noncomputable def h2 (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-! ## Part I: the symmetric `q = 1/2` endpoint (manuscript Theorems 1.1 and 1.2) -/

/-- **H0 (the endpoint `|ρ| = 1`):** For every `N ≥ 0`, every balanced bounded
`f : {-1,1}^N → [-1,1]`, and every `ρ` with `|ρ| = 1`, `Δ_ρ(f) ≥ 0`, with `Δ_ρ(f) = 0`
if and only if `f` is Boolean. -/
def HalfEndpointOne : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → |ρ| = 1 →
      0 ≤ deficit ρ f ∧ (deficit ρ f = 0 ↔ IsBoolean f)

/-- **H1 (the high-correlation regime `9/10 ≤ |ρ| ≤ 1`):** For every `N ≥ 0`, every balanced
Boolean `f`, every `ρ` with `9/10 ≤ |ρ| ≤ 1`, `Δ_ρ(f) ≥ 0`. -/
def HalfHighRhoBoolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → 9 / 10 ≤ |ρ| → |ρ| ≤ 1 →
      0 ≤ deficit ρ f

/-- **H1e (equality cases of H1):** For `9/10 ≤ |ρ| < 1`, `Δ_ρ(f) = 0` if and only if
`f` is a dictator. -/
def HalfHighRhoBooleanEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → 9 / 10 ≤ |ρ| → |ρ| < 1 →
      (deficit ρ f = 0 ↔ IsDictator f)

/-- **H2 (the high-correlation regime, bounded inputs):** As H1, but for balanced bounded `f`. -/
def HalfHighRhoBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 9 / 10 ≤ |ρ| → |ρ| ≤ 1 →
      0 ≤ deficit ρ f

/-- **H2e (equality cases of H2):** For `9/10 ≤ |ρ| < 1`, `Δ_ρ(f) = 0` if and only if
`f` is a dictator. -/
def HalfHighRhoBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 9 / 10 ≤ |ρ| → |ρ| < 1 →
      (deficit ρ f = 0 ↔ IsDictator f)

/-- **H3 (Theorem 1.1, the full half-order range, Boolean inputs):** For every `N ≥ 0`, every
balanced Boolean `f`, and every `ρ ∈ [-1, 1]`, `Δ_ρ(f) ≥ 0`. -/
def HalfFullBoolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → |ρ| ≤ 1 →
      0 ≤ deficit ρ f

/-- **H3e (equality cases of H3):** For `0 < |ρ| < 1`, `Δ_ρ(f) = 0` if and only if `f` is a
dictator. -/
def HalfFullBooleanEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → 0 < |ρ| → |ρ| < 1 →
      (deficit ρ f = 0 ↔ IsDictator f)

/-- **H4 (Theorem 1.2, the full half-order range, bounded inputs):** For every `N ≥ 0`, every
balanced bounded `f : {-1,1}^N → [-1,1]`, and every `ρ ∈ [-1, 1]`, `Δ_ρ(f) ≥ 0`. -/
def HalfFullBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 →
      0 ≤ deficit ρ f

/-- **H4e (equality cases of H4):** For `0 < |ρ| < 1`, `Δ_ρ(f) = 0` if and only if `f` is a
dictator. -/
def HalfFullBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
      (deficit ρ f = 0 ↔ IsDictator f)

/-! ## Part II: the balanced Courtade–Kumar limit and `q ∈ [1/2, 2]` (manuscript Section 3) -/

/-- **C0 (balanced Courtade–Kumar, bounded):** For every `N ≥ 0`, every balanced bounded `f`, and
every `ρ ∈ [-1, 1]`,
`E[h_2((1 + T_ρ f)/2)] ≥ h_2((1 + |ρ|)/2)`. -/
def BalancedCKBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 →
      h2 ((1 + |ρ|) / 2) ≤ expect (fun x => h2 ((1 + noiseOp ρ f x) / 2))

/-- **C0e (equality cases of C0):** For `0 < |ρ| < 1`, equality holds if and only if `f` is a
dictator. -/
def BalancedCKBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
      (expect (fun x => h2 ((1 + noiseOp ρ f x) / 2)) = h2 ((1 + |ρ|) / 2) ↔ IsDictator f)

/-- **C1 (the concave half, `q ∈ [1/2, 1]`):** For `1/2 ≤ q ≤ 1` and `|ρ| ≤ 1`,
`S_q(|ρ|) ≤ E[S_q(T_ρ f)]` for balanced bounded `f`. -/
def QHalfToOneBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 → 1 / 2 ≤ q → q ≤ 1 →
      Sq q |ρ| ≤ expect (fun x => Sq q (noiseOp ρ f x))

/-- **C1e (equality cases of C1):** For `1/2 ≤ q < 1` and `0 < |ρ| < 1`, equality holds if and
only if `f` is a dictator. -/
def QHalfToOneBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 → 1 / 2 ≤ q → q < 1 →
      (expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| ↔ IsDictator f)

/-- **C2 (the convex half, `q ∈ [1, 2]`):** For `1 ≤ q ≤ 2` and `|ρ| ≤ 1`,
`E[S_q(T_ρ f)] ≤ S_q(|ρ|)` for balanced bounded `f`. -/
def QOneToTwoBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 → 1 ≤ q → q ≤ 2 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|

/-- **C2e (equality cases of C2):** For `1 < q ≤ 2` and `0 < |ρ| < 1`, equality holds if and only
if `f` is a dictator. -/
def QOneToTwoBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 → 1 < q → q ≤ 2 →
      (expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| ↔ IsDictator f)

/-! ## Part III: the sharp upper endpoint `q = 9` (manuscript Theorem 1.3) -/

/-- **Q9a (the endpoint `q = 9`, Boolean inputs):** For all `N ≥ 0`, balanced Boolean `f`, and
`|ρ| ≤ 1`, `E[F_9(T_ρ f)] ≤ F_9(|ρ|)`. -/
def Q9AtNineBoolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → |ρ| ≤ 1 →
      expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 |ρ|

/-- **Q9b (the endpoint `q = 9`, bounded inputs):** For all `N ≥ 0`, balanced bounded `f`, and
`|ρ| ≤ 1`, `E[F_9(T_ρ f)] ≤ F_9(|ρ|)`. -/
def Q9AtNineBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 →
      expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 |ρ|

/-- **Q9c (equality cases at `q = 9`):** For `0 < |ρ| < 1`, equality holds if and only if
`f` is a dictator. -/
def Q9AtNineBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
      (expect (fun x => F9 (noiseOp ρ f x)) = F9 |ρ| ↔ IsDictator f)

/-! ## Part IV: the unified interval consequence (manuscript Corollary 3.6) -/

/-- **I1 (the conjecture on `q ∈ [2, 9]`, Boolean inputs):**
`E[S_q(T_ρ f)] ≤ S_q(|ρ|)` for `2 ≤ q ≤ 9`. -/
def Q9Interval29Boolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBoolean f → |ρ| ≤ 1 → 2 ≤ q → q ≤ 9 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|

/-- **I2 (Corollary 3.6 on `q ∈ [1, 9]`, Boolean inputs):**
`E[S_q(T_ρ f)] ≤ S_q(|ρ|)` for `1 ≤ q ≤ 9`. -/
def Q9Interval19Boolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBoolean f → |ρ| ≤ 1 → 1 ≤ q → q ≤ 9 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|

/-- **I3 (Corollary 3.6 on `q ∈ [1, 9]`, bounded inputs):**
`E[S_q(T_ρ f)] ≤ S_q(|ρ|)` for `1 ≤ q ≤ 9` and balanced bounded `f`. -/
def Q9Interval19Bounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 → 1 ≤ q → q ≤ 9 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|

/-- **I4 (equality cases of Corollary 3.6):** For `1 < q ≤ 9` and `0 < |ρ| < 1`,
`E[S_q(T_ρ f)] = S_q(|ρ|)` if and only if `f` is a dictator. -/
def Q9Interval19BoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 → 1 < q → q ≤ 9 →
      (expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| ↔ IsDictator f)

/-! ## Sanity checks on the specification itself -/

/-- `D 0 = √2` and `D ±1 = 1`: the half-order functional takes the dictator value `√2` at
`ρ = 0` and `1` at `|ρ| = 1`. -/
example : D 0 = Real.sqrt 2 ∧ D 1 = 1 ∧ D (-1) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [D]
  · norm_num [D]
  · norm_num [D]

/-- `F9 0 = 0` and `F9 ±1 = 255`: the polynomial potential at `q = 9` is `0` at the origin
and `256 - 1 = 255` at the endpoints. -/
example : F9 0 = 0 ∧ F9 1 = 255 ∧ F9 (-1) = 255 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [F9]
  · norm_num [F9]
  · norm_num [F9]

end SymQStab.Spec


