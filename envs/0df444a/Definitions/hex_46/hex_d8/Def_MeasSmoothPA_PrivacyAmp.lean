-- Prove2me | Definitions.hex_46.hex_d8.Def_MeasSmoothPA_PrivacyAmp
-- name    : MeasSmoothPA_PrivacyAmp
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:34.184479+00:00
-- url     : https://prove2.me/theorems/46d86ea9-9034-50da-8815-0aad5357a75e
-- title:
--   CQ states, hashing (21), 2*-universal families (83), extractable randomness $\ell_\varepsilon$ (22) and $\ell^{\mathfrak F}_\varepsilon$ (141), best error (153), $p'_{\rm guess}$ (C6), $\Phi^{-1}$
-- statement:
--   * A **classical–quantum operator** is $R_{XE}=\sum_x|x\rangle\langle x|\otimes R_{E,x}$; a **CQ state** is $\rho_{XE}=\sum_xp_X(x)|x\rangle\langle x|\otimes\rho_{E,x}$ with a probability distribution $p_X$ on a finite alphabet $\mathcal X$ and states $\rho_{E,x}$. $R_E=\sum_xR_{E,x}$.
--   * For $f:\mathcal X\to\mathcal Z$, $R^f_{ZE}=\sum_z|z\rangle\langle z|\otimes\sum_{x:f(x)=z}R_{E,x}$ (21), (88).
--   * A **hash family** is a distribution on functions $f:\mathcal X\to\mathcal Z$, $\mathbb E_f$ its expectation; it is **2*-universal** (83) if $\Pr_f[f(x)=f(x')]=\frac1{|\mathcal Z|}$ for all $x\neq x'$.
--   * **Extractable randomness** (22): $\ell_\varepsilon(\rho_{XE})=\max\{\log|\mathcal Z|\mid\mathbb E_f\|\rho^f_{ZE}-\frac{\mathbb 1_Z}{|\mathcal Z|}\otimes\rho_E\|_+\le\varepsilon\}$ over output sizes and all distributions on functions $f:\mathcal X\to\mathcal Z$; $\ell^{\mathfrak F}_\varepsilon$ (141) restricts the distribution to a class $\mathfrak F$ (here the 2*-universal ones).
--   * **Best error** (153): $\varepsilon(\rho_{XE},\log|\mathcal Z|)=\min_{f:\mathcal X\to\mathcal Z}\frac12\|\rho^f_{ZE}-\frac{\mathbb 1_Z}{|\mathcal Z|}\otimes\rho_E\|_1$.
--   * $\rho_{XE}^{\otimes n}$ is the CQ state on $\mathcal X^n$, $E^n$ with $p_{X^n}(x^n)\rho_{E^n,x^n}=\bigotimes_i p_X(x_i)\rho_{E,x_i}$.
--   * **Parametrised guessing probability** (C6): $p'_{\rm guess}(X|E,t)_\rho=\sup\{\sum_xp_X(x)\operatorname{Tr}M_{E,x}\rho_{E,x}\mid0\le M_{E,x}\le t\mathbb 1_E\ \forall x,\ \sum_xM_{E,x}\le\mathbb 1_E\}$.
--   * $\Phi^{-1}$ is the inverse of the standard normal cumulative distribution function $\Phi$.
--
--   **Formalization Note** A CQ operator is given by its blocks `R : X → Matrix E E ℂ` and `cqOp R` is the block-diagonal matrix on `X × E`; a CQ state by the blocks `ρ x = p_X(x) ρ_{E,x}` (each PSD, total trace 1). A hash family is a probability vector on all functions `X → Z` (expectations depend only on the induced distribution on functions, p. 9). $\ell_\varepsilon$ and $\ell^{\mathfrak F}_\varepsilon$ are suprema in `EReal` of $\log m$ over sizes $m\ge1$ (for $\varepsilon<1$ the feasible sizes are bounded and contain $m=1$, so this is the maximum). The best error is the minimum over the finite nonempty set of functions into `Fin m`, $m\ge1$. $p'_{\rm guess}$ is in `ℝ≥0∞` (its values are nonnegative). $\Phi^{-1}(\varepsilon)=\inf\{t\mid\Phi(t)\ge\varepsilon\}$ with $\Phi$ the CDF of `gaussianReal 0 1`, the inverse of the continuous strictly increasing $\Phi$ on $(0,1)$.
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Eqs. (19)-(22), pp. 8-9; Eq. (83), p. 23; Eq. (141), p. 36; Eq. (153), p. 39; Eq. (C6), p. 52; Φ^{-1}, p. 38

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-!
# Classical–quantum states, hashing, extractable randomness and guessing probability

Regula and Tomamichel, arXiv:2603.04493v5, Section II.2 (Eqs. (19)-(22), pp. 8-9), Eq. (83)
(p. 23), Eq. (141) (p. 36), Eq. (153) (p. 39), Eq. (C6) (p. 52), and `Φ^{-1}` (p. 38).

* A CQ operator `R_XE = Σ_x |x⟩⟨x| ⊗ R_{E,x}` is given by its blocks `R : X → Matrix E E ℂ`;
  `cqOp R` is the block-diagonal matrix on `X × E`. A **CQ state**
  `ρ_XE = Σ_x p_X(x)|x⟩⟨x| ⊗ ρ_{E,x}` is given by its subnormalised blocks `ρ x = p_X(x) ρ_{E,x}`
  (`IsCQState`: each block `≥ 0`, total trace `1`); `p_X(x) = Tr ρ x` and `ρ_{E,x} = ρ x / p_X(x)`
  recover the paper's data, and every pair `(p_X, {ρ_{E,x}})` gives such blocks.
* `marg R = R_E = Σ_x R_{E,x}`, `hashOut f R = (R^f_{E,z})_z` with `R^f_{E,z} = Σ_{x : f(x) = z} R_{E,x}`,
  so `cqOp (hashOut f ρ) = ρ^f_ZE` (21), (88).
* A hash family is a probability distribution on the finite set of all functions `f : X → Z`
  (`HashFamily`, weights `w f ≥ 0` summing to `1`); `𝔼_f g(f) = Σ_f w(f) g(f)`. A distribution on an
  indexed family `F = {f_s}` and the distribution it induces on functions give the same
  expectations, which is all the paper uses (p. 9).
* 2*-universality (83): `Pr_f[f(x) = f(x')] = 1/|Z|` for all `x ≠ x'`.
* `extractable ε ρ = ℓ_ε(ρ_XE)` (22): the largest `log |Z|` (`|Z| = m ≥ 1`) for which some
  distribution on functions `X → Z` has `𝔼_f ‖ρ^f_ZE - 𝟙_Z/|Z| ⊗ ρ_E‖₊ ≤ ε`, as a supremum in
  `EReal` (a maximum for `ε < 1`, where the feasible sizes are bounded; `+∞` if they are not).
* `extractableUniv ε ρ = ℓ^𝔉_ε(ρ_XE)` (141) with `𝔉` the 2*-universal distributions.
* `optErr ρ m = ε(ρ_XE, log m) = min_{f : X → Z} ½‖ρ^f_ZE - 𝟙_Z/|Z| ⊗ ρ_E‖₁` (153), `|Z| = m ≥ 1`.
* `cqPow ρ n`: the blocks of `ρ_XE^{⊗n}` on `X^n × E^n`.
* `pGuess' ρ t = p'_guess(X|E, t)_ρ` (C6).
* `stdNormalQuantile ε = Φ^{-1}(ε)`, `Φ` the standard normal CDF.
-/

section CQ

variable {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]

/-- The CQ operator `Σ_x |x⟩⟨x| ⊗ R_{E,x}` on `X × E` with blocks `R x`. -/
def cqOp (R : X → Matrix E E ℂ) : Matrix (X × E) (X × E) ℂ :=
  fun a b => if a.1 = b.1 then R a.1 a.2 b.2 else 0

/-- A CQ state `ρ_XE = Σ_x p_X(x)|x⟩⟨x| ⊗ ρ_{E,x}`, given by the blocks `ρ x = p_X(x) ρ_{E,x}`:
each block is positive semidefinite and the total trace is `1` (p. 8). -/
def IsCQState (ρ : X → Matrix E E ℂ) : Prop :=
  (∀ x, (ρ x).PosSemidef) ∧ ∑ x, (ρ x).trace = 1

/-- The marginal `R_E = Tr_X R_XE = Σ_x R_{E,x}`. -/
def marg (R : X → Matrix E E ℂ) : Matrix E E ℂ := ∑ x, R x

/-- The blocks of `R^f_ZE = Σ_z |z⟩⟨z| ⊗ Σ_{x : f(x) = z} R_{E,x}` (21), (88). -/
def hashOut {Z : Type*} [DecidableEq Z] (f : X → Z) (R : X → Matrix E E ℂ) :
    Z → Matrix E E ℂ :=
  fun z => ∑ x ∈ Finset.univ.filter (fun x => f x = z), R x

/-- The operator `R^f_ZE - 𝟙_Z/|Z| ⊗ R_E`. -/
noncomputable def hashDiff {Z : Type*} [Fintype Z] [DecidableEq Z] (f : X → Z)
    (R : X → Matrix E E ℂ) : Matrix (Z × E) (Z × E) ℂ :=
  cqOp (hashOut f R) - (((Fintype.card Z : ℂ)⁻¹ • (1 : Matrix Z Z ℂ)) ⊗ₖ marg R)

/-- The trace-distance error `½‖ρ^f_ZE - 𝟙_Z/|Z| ⊗ ρ_E‖₁` of a hash function `f`. -/
noncomputable def hashErr {Z : Type*} [Fintype Z] [DecidableEq Z] (f : X → Z)
    (ρ : X → Matrix E E ℂ) : ℝ :=
  (1 / 2) * traceNorm (hashDiff f ρ)

/-- A probability distribution on the functions `X → Z` (a random hash function). -/
structure HashFamily (X Z : Type*) [Fintype X] [DecidableEq X] [Fintype Z] where
  /-- the probability of each function -/
  w : (X → Z) → ℝ
  nonneg : ∀ f, 0 ≤ w f
  sum_one : ∑ f, w f = 1

/-- The expectation `𝔼_f g(f) = Σ_f w(f) g(f)`. -/
def HashFamily.expect {Z : Type*} [Fintype Z] (μ : HashFamily X Z) (g : (X → Z) → ℝ) : ℝ :=
  ∑ f, μ.w f * g f

/-- 2*-universality (83): `Pr_f[f(x) = f(x')] = 1/|Z|` for all `x ≠ x'`. -/
def HashFamily.IsTwoStarUniversal {Z : Type*} [Fintype Z] [DecidableEq Z]
    (μ : HashFamily X Z) : Prop :=
  ∀ x x' : X, x ≠ x' →
    ∑ f ∈ Finset.univ.filter (fun f : X → Z => f x = f x'), μ.w f = 1 / (Fintype.card Z : ℝ)

/-- Extractable randomness with trace-distance error `ε` (22):
`ℓ_ε(ρ_XE) = max{log |Z| | 𝔼_f ‖ρ^f_ZE - 𝟙_Z/|Z| ⊗ ρ_E‖₊ ≤ ε}` over output sizes `|Z| = m ≥ 1` and
all distributions on functions `f : X → Z` (supremum in `EReal`). -/
noncomputable def extractable (ε : ℝ) (ρ : X → Matrix E E ℂ) : EReal :=
  ⨆ (m : ℕ) (_ : 1 ≤ m ∧ ∃ μ : HashFamily X (Fin m),
      μ.expect (fun f => plusNorm (hashDiff f ρ)) ≤ ε),
    ((Real.log m : ℝ) : EReal)

/-- Extractable randomness restricted to 2*-universal hash families, `ℓ^𝔉_ε(ρ_XE)` (141) with
`𝔉` the class of 2*-universal distributions. -/
noncomputable def extractableUniv (ε : ℝ) (ρ : X → Matrix E E ℂ) : EReal :=
  ⨆ (m : ℕ) (_ : 1 ≤ m ∧ ∃ μ : HashFamily X (Fin m), μ.IsTwoStarUniversal ∧
      μ.expect (fun f => plusNorm (hashDiff f ρ)) ≤ ε),
    ((Real.log m : ℝ) : EReal)

/-- The best achievable error at output size `|Z| = m` (153):
`ε(ρ_XE, log m) = min_{f : X → Z} ½‖ρ^f_ZE - 𝟙_Z/|Z| ⊗ ρ_E‖₁` (a minimum over the finite nonempty
set of functions when `m ≥ 1`). -/
noncomputable def optErr (ρ : X → Matrix E E ℂ) (m : ℕ) : ℝ :=
  ⨅ f : X → Fin m, hashErr f ρ

/-- The parametrised guessing probability (C6):
`p'_guess(X|E, t)_ρ = sup{Σ_x p_X(x) Tr M_{E,x} ρ_{E,x} | 0 ≤ M_{E,x} ≤ t𝟙_E ∀x, Σ_x M_{E,x} ≤ 𝟙_E}`,
with `p_X(x) ρ_{E,x} = ρ x`. -/
noncomputable def pGuess' (ρ : X → Matrix E E ℂ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (M : X → Matrix E E ℂ)
    (_ : (∀ x, (M x).PosSemidef ∧ ((t : ℂ) • (1 : Matrix E E ℂ) - M x).PosSemidef) ∧
      (1 - ∑ x, M x).PosSemidef),
    ENNReal.ofReal (∑ x, (M x * ρ x).trace.re)

end CQ

/-- The blocks of the i.i.d. CQ state `ρ_XE^{⊗n}` on `X^n × E^n`:
`(ρ^{⊗n})_{E^n, x^n} = ⊗_i ρ_{E, x_i}` (block entries are products). -/
def cqPow {X E : Type*} (ρ : X → Matrix E E ℂ) (n : ℕ) :
    (Fin n → X) → Matrix (Fin n → E) (Fin n → E) ℂ :=
  fun xs e e' => ∏ i, ρ (xs i) (e i) (e' i)

/-- The inverse `Φ^{-1}(ε)` of the standard normal cumulative distribution function `Φ`
(p. 38), as the quantile `inf{t | Φ(t) ≥ ε}` (the inverse of the continuous, strictly increasing
`Φ` for `ε ∈ (0,1)`). -/
noncomputable def stdNormalQuantile (ε : ℝ) : ℝ :=
  sInf {t : ℝ | ε ≤ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t}

end MeasSmoothPA


