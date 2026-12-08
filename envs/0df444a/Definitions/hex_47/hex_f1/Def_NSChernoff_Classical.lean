-- Prove2me | Definitions.hex_47.hex_f1.Def_NSChernoff_Classical
-- name    : NSChernoff_Classical
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:22.888487+00:00
-- url     : https://prove2.me/theorems/47f141eb-3585-5bc3-aac2-160770b67af4
-- title:
--   Classical test functions, Bayesian errors (2), (6), (21), product measures, densities dP_i/d(P0+P1), Chernoff target A(s), maximum-likelihood tests λ*, λ*_n
-- statement:
--   Let $(\Omega,\Sigma)$ be an arbitrary measurable space and $P_0,P_1$ measures on it (probability measures in every theorem).
--
--   1. **Test function (pp. 1, 5).** A measurable $\varphi:\Omega\to\mathbb R$ with $0\le\varphi\le1$.
--   2. **(2).** $\mathrm{Err}(\varphi)=\tfrac12\big(E_{P_0}\varphi+E_{P_1}(1-\varphi)\big)\in[0,\infty]$.
--   3. **(21).** The Appendix's unhalved error $E_{P_0}\varphi+E_{P_1}(1-\varphi)$.
--   4. **(6).** $\Delta(P_0,P_1)=\inf_{\varphi\text{ test}}\mathrm{Err}(\varphi)$, an infimum in $[0,\infty]$.
--   5. **Products.** $P^n$ is the product measure on $\Omega^n=\mathrm{Fin}\,n\to\Omega$.
--   6. **Densities.** $p_i=dP_i/d\mu$ with $\mu=P_0+P_1$ (Radon–Nikodym derivatives, $[0,\infty]$-valued).
--   7. **(8).** $A(s)=\int p_1^s\,p_0^{1-s}\,d\mu$ with $0^0=1$, so $A(0)=A(1)=1$ for probability measures; the Chernoff bound is $\inf_{0\le s\le1}\log A(s)$ in $[-\infty,\infty]$ ($\log0=-\infty$).
--   8. **Maximum-likelihood tests.** For densities $p_0,p_1$: $\lambda^*=\mathbf 1\{p_1>p_0\}$ (p. 7); on $n$ observations $\lambda^*_n(\omega)=\mathbf 1\{\prod_jp_1(\omega_j)>\prod_jp_0(\omega_j)\}$ (p. 11).
--   9. **Normalized logarithm.** $(1/n)\log x$ for $x\in[0,\infty]$, computed in the extended reals.
--
--   **Formalization Note** Expectations of $[0,1]$-valued functions are lower Lebesgue integrals, so no integrability condition or junk value enters. `normLog 0 x = 0` is only used inside limits as $n\to\infty$ or for $n\ge1$.
-- source:
--   arXiv:quant-ph/0607216v2, Section 2, Eqs. (2), (6), (8), pp. 5-7; Appendix, steps 1-2 and (21), pp. 10-13

import Mathlib

open MeasureTheory
open scoped ENNReal

/-!
Classical objects of M. Nussbaum and A. Szkoła, *The Chernoff lower bound for symmetric quantum
hypothesis testing*, arXiv:quant-ph/0607216v2, Section 2 (pp. 5–7) and Appendix (pp. 10–17).

Conventions.
* `(Ω, Σ)` is an arbitrary measurable space; `P0, P1` are measures on it (probability measures in
  every theorem). Expectations of `[0, 1]`-valued functions are lower Lebesgue integrals in `[0, ∞]`
  (`ENNReal.ofReal` of the integrand), so no integrability side condition and no junk value enters.
* A test function (p. 1, p. 5) is a measurable `φ : Ω → ℝ` with `0 ≤ φ ≤ 1`; `φ(ω)` is the
  probability of deciding for `H1`.
* `P^n` is the product measure `Measure.pi (fun _ : Fin n => P)` on `Ω^n = Fin n → Ω`.
* Densities are Radon–Nikodym derivatives `p_i = dP_i/dμ` with respect to `μ = P0 + P1`
  (`[0, ∞]`-valued). Powers are `ENNReal` powers, with `0 ^ 0 = 1`, so `A(0) = A(1) = 1` as on p. 11.
* Logarithms are `ENNReal.log : [0, ∞] → EReal` with `log 0 = ⊥ = −∞`; `(1/n) log x` is computed in
  `EReal`.
-/

noncomputable section

namespace NSChernoff

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A (classical) test function (pp. 1, 5): a measurable `φ : Ω → ℝ` with `0 ≤ φ ≤ 1`. -/
def IsTestFn (φ : Ω → ℝ) : Prop :=
  Measurable φ ∧ ∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1

/-- (2), p. 5: the Bayesian error probability with equal priors,
`Err(φ) = ½ (E_{P0} φ + E_{P1} (1 − φ))`. -/
def testErr (P0 P1 : Measure Ω) (φ : Ω → ℝ) : ℝ≥0∞ :=
  2⁻¹ * (∫⁻ ω, ENNReal.ofReal (φ ω) ∂P0 + ∫⁻ ω, ENNReal.ofReal (1 - φ ω) ∂P1)

/-- The Appendix's error functional (21), p. 13, without the factor `½` of (2):
`E_{P0} φ + E_{P1} (1 − φ)`. -/
def testErrSum (P0 P1 : Measure Ω) (φ : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (φ ω) ∂P0 + ∫⁻ ω, ENNReal.ofReal (1 - φ ω) ∂P1

/-- (6), p. 6: the minimal Bayesian error probability `Δ(P0, P1) = inf_φ Err(φ)` over all test
functions (an infimum in `[0, ∞]`; it lies in `[0, ½]` for probability measures). -/
def bayesErr (P0 P1 : Measure Ω) : ℝ≥0∞ :=
  ⨅ (φ : Ω → ℝ) (_ : IsTestFn φ), testErr P0 P1 φ

/-- The product measure `P^n` of `n` i.i.d. observations, on `Ω^n = Fin n → Ω`. -/
abbrev prodMeasure (P : Measure Ω) (n : ℕ) : Measure (Fin n → Ω) :=
  Measure.pi fun _ : Fin n => P

/-- The density `p0 = dP0/dμ`, `μ = P0 + P1` (Theorem 2.1, p. 7; Appendix step 1, p. 10). -/
def dens0 (P0 P1 : Measure Ω) : Ω → ℝ≥0∞ :=
  P0.rnDeriv (P0 + P1)

/-- The density `p1 = dP1/dμ`, `μ = P0 + P1`. -/
def dens1 (P0 P1 : Measure Ω) : Ω → ℝ≥0∞ :=
  P1.rnDeriv (P0 + P1)

/-- The Chernoff target `A(s) = ∫ p1^s p0^{1−s} dμ`, `μ = P0 + P1` ((8), p. 7; p. 10), with
`0 ^ 0 = 1`, so `A(0) = P0(Ω)` and `A(1) = P1(Ω)`. -/
def affinity (P0 P1 : Measure Ω) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, dens1 P0 P1 ω ^ s * dens0 P0 P1 ω ^ (1 - s) ∂(P0 + P1)

/-- The classical Chernoff bound `inf_{0 ≤ s ≤ 1} log A(s) = inf_{0 ≤ s ≤ 1} H(s)` (r.h.s. of (8)),
in `EReal` (`−∞` when `P0 ⊥ P1`). It is an infimum, not necessarily attained (p. 7). -/
def chernoffExponent (P0 P1 : Measure Ω) : EReal :=
  ⨅ s ∈ Set.Icc (0 : ℝ) 1, ENNReal.log (affinity P0 P1 s)

open Classical in
/-- The maximum-likelihood test `λ* = 1{p1 − p0 > 0}` for given densities `p0, p1` (p. 7). -/
def mlTestOf {X : Type*} (p0 p1 : X → ℝ≥0∞) : X → ℝ :=
  fun x => if p0 x < p1 x then 1 else 0

/-- The maximum-likelihood test on `n` observations (Appendix step 2, p. 11):
`λ*_n = 1{∏_j p1(ω_j) > ∏_j p0(ω_j)}`, with `p_i = dP_i/d(P0 + P1)`. -/
def mlTest (P0 P1 : Measure Ω) (n : ℕ) : (Fin n → Ω) → ℝ :=
  mlTestOf (fun ω => ∏ j, dens0 P0 P1 (ω j)) (fun ω => ∏ j, dens1 P0 P1 (ω j))

/-- The normalized logarithm `(1/n) log x` in `EReal` (`log 0 = −∞`). At `n = 0` it is `0`; it is
only used inside limits along `n → ∞` or for `n ≥ 1`. -/
def normLog (n : ℕ) (x : ℝ≥0∞) : EReal :=
  (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log x

end NSChernoff


