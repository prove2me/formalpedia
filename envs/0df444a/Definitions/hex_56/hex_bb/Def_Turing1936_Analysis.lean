-- Prove2me | Definitions.hex_56.hex_bb.Def_Turing1936_Analysis
-- name    : Turing1936_Analysis
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:12.281575+00:00
-- url     : https://prove2.me/theorems/56bb8cb1-0c72-5d24-9162-f41b95cb4ba7
-- title:
--   Computable variables, computable sequences of computable numbers, computable convergence, the Correction's rules and correspondences, Bessel functions
-- statement:
--   * $\alpha_n=\tan(\pi(\beta_n-\tfrac12))$, or $0$ if $\beta_n\in\{0,1\}$ (§10, p. 254). $f$ is a **computable function of a computable variable** if $f(\alpha_n)=\alpha_{\varphi(n)}$ for every satisfactory $n$, for a computable $\varphi$ with satisfactory values at satisfactory arguments.
--   * A **computable sequence of computable numbers** is $a_k=\alpha_{\varphi(k)}$ with $\varphi$ computable and every $\varphi(k)$ satisfactory.
--   * $\gamma_n$ **converges computably** if there is a computable $N(k)$ of an integral variable with $|\gamma_n-\gamma_m|<2^{-k}$ for $n,m>N(k)$ (corrected modulus; the paper's $N(\varepsilon)$ is a function of the computable variable $\varepsilon$).
--   * A **rule** $\rho:\mathbb N\to\mathbb N$ codes rationals $a_n,b_n$ (via `Nat.unpair` and a fixed enumeration of $\mathbb Q$); it is **nested** if $a_n\le a_{n+1}<b_{n+1}\le b_n$ and $b_n-a_n<2^{-n}$ for $n\ge1$; $r$ is an **index** of $\rho$ if $r$ is satisfactory and $\rho=\gamma(\alpha,\cdot)$ for the sequence $\alpha$ of $M(r)$ (with infinitely many 0s).
--   * The **terminating binary expansion** of $y\in[0,1)$ has $k$-th figure $\lfloor 2^{k+1}y\rfloor\bmod 2$; the **modified correspondence** sends $i\,1^n\,0\,c_1c_2\dots$ to $(2i-1)n+\sum_{r\ge1}(2c_r-1)(2/3)^r$.
--   * $J_\nu(x)=\sum_{k\ge0}(-1)^k(x/2)^{2k+\nu}/(k!\,\Gamma(k+\nu+1))$ for integer $\nu$.
-- source:
--   Turing, Proc. London Math. Soc. (2) 42 (1937) 230–265 and (2) 43 (1937) 544–546; §10 pp. 254–257; Correction pp. 545–546

import Mathlib
import Definitions.hex_47.hex_d7.Def_Turing1936_Defines

/-!
# Computable variables, computable convergence, and the Correction's correspondences

Turing, Proc. London Math. Soc. (2) 42, §10 (pp. 254–257) and *A Correction*,
Proc. London Math. Soc. (2) 43, pp. 545–546.

* `αₙ = tan(π(βₙ − ½))`, or `0` when `βₙ ∈ {0, 1}`, with `βₙ` the number computed by `M(n)`
  (p. 254–255); used only for satisfactory `n`.
* A computable function of a computable variable is given, as on p. 255, by a computable
  `φ` on integers mapping satisfactory numbers to satisfactory numbers, `f(αₙ) = α_{φ(n)}`.
* A computable sequence of computable numbers (p. 255: "similar definitions may be given") is
  `n ↦ α_{φ(n)}` with `φ` computable and every `φ(n)` satisfactory.
* **Computable convergence (correction, p. 256).** The modulus is a computable function `N(k)`
  of an integral variable with `|γₙ − γₘ| < 2⁻ᵏ` for `n, m > N(k)`, in place of "a computable
  integral valued function `N(ε)` of the computable variable `ε`".
-/

namespace Turing1936

/-- `αₙ = tan(π(βₙ − ½))`, unless `βₙ = 0` or `βₙ = 1`, in which case `αₙ = 0` (§10, p. 255). -/
noncomputable def alphaN (n : ℕ) : ℝ :=
  if betaN n = 0 ∨ betaN n = 1 then 0 else Real.tan (Real.pi * (betaN n - 1 / 2))

/-- `f` is a computable function of a computable variable (§10, p. 255): there is a computable
`φ` (first definition) whose value at every satisfactory argument is satisfactory, with
`f(αₙ) = α_{φ(n)}` for every satisfactory `n`. Only the values of `f` at computable numbers
matter. -/
def IsCompFnCV (f : ℝ → ℝ) : Prop :=
  ∃ φ : ℕ → ℕ, CompFn φ ∧ (∀ n, Satisfactory n → Satisfactory (φ n)) ∧
    ∀ n, Satisfactory n → f (alphaN n) = alphaN (φ n)

/-- `a` is a computable sequence of computable numbers: `aₙ = α_{φ(n)}` for a computable `φ`
(first definition) all of whose values are satisfactory. -/
def IsCompSeqOfCompNums (a : ℕ → ℝ) : Prop :=
  ∃ φ : ℕ → ℕ, CompFn φ ∧ (∀ n, Satisfactory (φ n)) ∧ ∀ n, a n = alphaN (φ n)

/-- The sequence `γ` converges computably (§10, p. 256, with the corrected modulus): there is a
computable function `N` of an integral variable such that `|γₙ − γₘ| < 2⁻ᵏ` whenever
`n > N(k)` and `m > N(k)`. -/
def ConvergesComputably (γ : ℕ → ℝ) : Prop :=
  ∃ N : ℕ → ℕ, CompFn N ∧ ∀ k n m, N k < n → N k < m → |γ n - γ m| < (1 / 2 : ℝ) ^ k

/-! ### The Correction (pp. 545–546) -/

/-- The rational coded by a natural number (a fixed enumeration of `ℚ`). -/
def ratOfNat (k : ℕ) : ℚ := Denumerable.ofNat ℚ k

/-- The rationals `aₙ`, `bₙ` given by a rule `ρ : ℕ → ℕ` (the pair `(aₙ, bₙ)` coded by `ρ(n)`). -/
def ruleA (ρ : ℕ → ℕ) (n : ℕ) : ℚ := ratOfNat (Nat.unpair (ρ n)).1
def ruleB (ρ : ℕ → ℕ) (n : ℕ) : ℚ := ratOfNat (Nat.unpair (ρ n)).2

/-- The hypotheses of (A) on the pairs (`n` ranges over the positive integers):
`aₙ ≤ aₙ₊₁ < bₙ₊₁ ≤ bₙ` and `bₙ − aₙ < 2⁻ⁿ`. -/
def IsNestedRule (ρ : ℕ → ℕ) : Prop :=
  ∀ n, 1 ≤ n → ruleA ρ n ≤ ruleA ρ (n + 1) ∧ ruleA ρ (n + 1) < ruleB ρ (n + 1) ∧
    ruleB ρ (n + 1) ≤ ruleB ρ n ∧ ((ruleB ρ n - ruleA ρ n : ℚ) : ℝ) < (1 / 2 : ℝ) ^ n

/-- `r` is an index of the rule `ρ` ("the rule of formation", Correction p. 545): `r` is a
satisfactory number and `ρ(n) = γ(α, n)` for the sequence `α` computed by `M(r)`, which has
infinitely many `0`s. -/
def IsRuleIndex (r : ℕ) (ρ : ℕ → ℕ) : Prop :=
  Satisfactory r ∧ (∀ N, ∃ i, N ≤ i ∧ dnSeq r i = false) ∧ ∀ n, ρ n = gammaFn (dnSeq r) n

/-- The binary expansion of `y ∈ [0,1)` with the convention that the expansion of a number
`m/2ⁿ` terminates with zeros: the `k`-th figure (from `k = 0`) is `⌊2^{k+1} y⌋ mod 2`. -/
noncomputable def binExpansion (y : ℝ) (k : ℕ) : Bool :=
  decide (⌊y * 2 ^ (k + 1)⌋ % 2 = 1)

/-- A sequence of the form `i 1ⁿ 0 c₁ c₂ …` (Correction, p. 546): some figure after the first
is `0`. -/
def HasModForm (s : ℕ → Bool) : Prop := ∃ j, s (j + 1) = false

/-- The real number `(2i − 1)n + Σ_{r ≥ 1} (2c_r − 1)(2/3)^r` that the modified correspondence
(Correction, p. 546) attaches to the sequence `i 1ⁿ 0 c₁ c₂ …` (`0` for sequences not of this
form; that value is never used). -/
noncomputable def modVal (s : ℕ → Bool) : ℝ :=
  haveI := Classical.propDecidable
  if h : ∃ j, s (j + 1) = false then
    (2 * (if s 0 then (1 : ℝ) else 0) - 1) * (Nat.find h : ℝ) +
      ∑' r : ℕ, (2 * (if s (Nat.find h + 1 + (r + 1)) then (1 : ℝ) else 0) - 1) *
        (2 / 3 : ℝ) ^ (r + 1)
  else 0

/-! ### Bessel functions of integer order (§10, p. 257) -/

/-- The Bessel function of the first kind of integer order `ν`,
`J_ν(x) = Σ_{k ≥ 0} (−1)ᵏ (x/2)^{2k+ν} / (k! Γ(k+ν+1))` (for `ν < 0` the terms with
`k + ν < 0` vanish, `1/Γ` being `0` at the poles, and `J_ν = (−1)^ν J_{−ν}`). -/
noncomputable def besselJ (ν : ℤ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * (x / 2) ^ (2 * (k : ℤ) + ν) /
    ((Nat.factorial k : ℝ) * Real.Gamma ((k : ℝ) + ν + 1))

end Turing1936


