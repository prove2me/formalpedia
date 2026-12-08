-- Prove2me | Definitions.hex_97.hex_52.Def_GaussEITomo_Sampling
-- name    : GaussEITomo_Sampling
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:55:08.169473+00:00
-- url     : https://prove2.me/theorems/9752983b-c8e9-583c-9fd2-e6bead533738
-- title:
--   Gaussian laws, empirical estimators, heterodyne tomography (Algorithm 1), $N_h$, $N_t$, $k$ and the mean energy
-- statement:
--   1. $N(m,\Sigma)$ is the Gaussian law on $\mathbb R^d$ with mean $m$ and covariance $\Sigma$ (S1) (Mathlib's multivariate Gaussian).
--   2. For samples $r_1,\dots,r_N$: $\hat\mu=\frac1N\sum_ir_i$ and $\hat\Sigma=\frac1N\sum_i(r_i-\hat\mu)(r_i-\hat\mu)^{\mathsf T}$ (S82).
--   3. $\chi=\sqrt d+\sqrt{2\log(2/\delta)}$ (natural logarithm; $d=n$ in Lemma 9, $d=2n$ for heterodyne samples) and $\zeta=2\chi/\sqrt N+2\chi^2/N$.
--   4. Heterodyne tomography (Algorithm 1, (S91)): $\hat m=\hat\mu_h$, $\hat V=2\hat\Sigma_h/(1-\zeta)-\mathbb 1$ with $\chi=\sqrt{2n}+\sqrt{2\log(2/\delta)}$. The estimators of Theorem 17 (S147): $\hat m=\hat\mu_h/2$, $\hat V=\hat\Sigma_h/(1-\zeta)$.
--   5. $N_h(n,\delta)=80(\sqrt{2n}+\sqrt{2\log(2/\delta)})^2$ (S109), $N_t(n,\varepsilon,\delta)=\big(\frac{21.5}{\varepsilon}n(\sqrt{2n}+\sqrt{2\log(2/\delta)})\big)^2$ (S124), and $k=\lceil\log_2\log_2\|V^{-1}\|_\infty\rceil$ (S122), set to $0$ when $\|V^{-1}\|_\infty\le2$.
--   6. The mean energy $E=\mathrm{Tr}[\hat E_n\rho(V,m)]=\mathrm{Tr}V/4+\|m\|_2^2/2$ (S17).
--   7. "With probability at least $p$, $Q$ holds" means: some measurable event of probability at least $p$ is contained in $\{Q\}$.
--
--   **Formalization Note** For $\|V^{-1}\|_\infty\le2$ the double logarithm is $\le0$ (also with Mathlib's conventions $\log0=0$ and $\log(-x)=\log x$), so `kRounds` $=\max(0,\lceil\cdot\rceil)$ is $0$ there.
-- source:
--   Bittel, Mele, Eisert, Mele, Energy-independent tomography of Gaussian states, arXiv:2508.14979v2, Eq. (S1), p. 10; Algorithm 1, p. 3; Lemma 9, p. 22; Theorem 10, pp. 23-24; Lemma 12, p. 26; Theorem 14, pp. 27-28; Theorem 17, p. 32; Eq. (S17), p. 13

import Mathlib
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_a1.hex_37.Def_AgnGaussTomo_opNorm

open MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature OscillatorCovariance)

namespace GaussEITomo

/-!
# Classical Gaussian samples, empirical estimators and the sample-size functions

Bittel, Mele, Eisert, Mele, *Energy-independent tomography of Gaussian states*,
arXiv:2508.14979v2, (S1) p. 10; Lemma 9 p. 22; Theorem 10 (S91)-(S92) p. 23-24;
Lemma 12 (S109) p. 26; Theorem 14 (S122)-(S124) pp. 27-28; Theorem 17 (S147) p. 32; (S17) p. 13.

* `gaussLaw m Σ` — the Gaussian law `N(m, C)` on `ι → ℝ` (S1): Mathlib's `multivariateGaussian`
  transported from `EuclideanSpace ℝ ι` to plain functions.
* `sampleMean r = (1/N) ∑_i r_i` and `empCov r = (1/N) ∑_i (r_i − µ̂)(r_i − µ̂)ᵀ` (S82).
* `chi d δ = √d + √(2 log(2/δ))` — the paper's `χ` with `d = n` in Lemma 9 and `d = 2n` for
  `2n`-dimensional heterodyne samples (S92); `zeta χ N = 2χ/√N + 2χ²/N`.
* `hetEstimate n δ r = (m̂, V̂)` with `m̂ = µ̂_h`, `V̂ = 2Σ̂_h/(1 − ζ) − 𝟙` (S91) (Algorithm 1).
* `transposeEstimate n δ r = (m̂, V̂)` with `m̂ = µ̂_h/2`, `V̂ = Σ̂_h/(1 − ζ)` (S147).
* `NhBound n δ = 80(√(2n) + √(2 log(2/δ)))²` (S109), (S123);
  `NtBound n ε δ = ((21.5/ε) n (√(2n) + √(2 log(2/δ))))²` (S124).
* `kRounds V = ⌈log₂ log₂ ‖V⁻¹‖∞⌉` (S122), taken as `0` when `‖V⁻¹‖∞ ≤ 2`.
* `meanEnergy V m = Tr V/4 + ‖m‖₂²/2`, the mean energy `Tr[Ê_n ρ(V, m)]` (S17).
* `WithProbAtLeast P p Q` — "with probability at least `p`, `Q` holds": there is a measurable
  event of probability at least `p` on which `Q` holds.

**Formalization Note.** Logarithms in `χ` are natural (`Real.log`), those in `k` binary
(`Real.logb 2`). `kRounds` is `Int.toNat ⌈log₂ log₂ ‖V⁻¹‖∞⌉`: for `‖V⁻¹‖∞ ≤ 2` the double
logarithm is `≤ 0` (Mathlib's `log 0 = 0` and `log` of a negative number make it `≤ 0` there
as well), so `k = 0`, the boundary convention max(0, ⌈·⌉). `V̂` and `ζ` use real division; the
estimators are only claimed to be valid where `ζ < 1`. The event formulation of
`WithProbAtLeast` avoids outer measures of non-measurable sets.
-/

/-- The Gaussian probability law `N(m, Σ)` on `ι → ℝ` (S1), from Mathlib's `multivariateGaussian`. -/
noncomputable def gaussLaw {ι : Type} [Fintype ι] [DecidableEq ι] (m : ι → ℝ)
    (C : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  (multivariateGaussian (WithLp.toLp 2 m) C).map (fun x => WithLp.ofLp x)

/-- The empirical mean `µ̂ = (1/N) ∑_{i ∈ [N]} r_i` (S82). -/
noncomputable def sampleMean {ι : Type} {N : ℕ} (r : Fin N → ι → ℝ) : ι → ℝ :=
  fun a => (1 / (N : ℝ)) * ∑ i, r i a

/-- The empirical covariance `Σ̂ = (1/N) ∑_{i ∈ [N]} (r_i − µ̂)(r_i − µ̂)ᵀ` (S82). -/
noncomputable def empCov {ι : Type} {N : ℕ} (r : Fin N → ι → ℝ) : Matrix ι ι ℝ :=
  fun a b => (1 / (N : ℝ)) * ∑ i, (r i a - sampleMean r a) * (r i b - sampleMean r b)

/-- `χ = √d + √(2 log(2/δ))` (Lemma 9 with `d = n`; (S92) with `d = 2n`). -/
noncomputable def chi (d : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt d + Real.sqrt (2 * Real.log (2 / δ))

/-- `ζ = 2χ/√N + 2χ²/N` (Lemma 9, (S92)). -/
noncomputable def zeta (χ : ℝ) (N : ℕ) : ℝ :=
  2 * χ / Real.sqrt N + 2 * χ ^ 2 / N

/-- Heterodyne tomography (Algorithm 1, (S91)-(S92)): from `N` outcomes `r_i ∈ ℝ²ⁿ` with failure
parameter `δ`, `m̂ = µ̂_h` and `V̂ = 2Σ̂_h/(1 − ζ) − 𝟙`, `ζ = zeta (chi (2n) δ) N`. -/
noncomputable def hetEstimate (n : ℕ) (δ : ℝ) {N : ℕ}
    (r : Fin N → InterleavedQuadrature (Fin n) → ℝ) :
    (InterleavedQuadrature (Fin n) → ℝ) × OscillatorCovariance (Fin n) :=
  (sampleMean r, (2 / (1 - zeta (chi (2 * n) δ) N)) • empCov r - 1)

/-- The estimators of Theorem 17 (S147): `m̂ = µ̂_h/2`, `V̂ = Σ̂_h/(1 − ζ)`,
`ζ = zeta (chi (2n) δ) N`. -/
noncomputable def transposeEstimate (n : ℕ) (δ : ℝ) {N : ℕ}
    (r : Fin N → InterleavedQuadrature (Fin n) → ℝ) :
    (InterleavedQuadrature (Fin n) → ℝ) × OscillatorCovariance (Fin n) :=
  ((1 / 2 : ℝ) • sampleMean r, (1 / (1 - zeta (chi (2 * n) δ) N)) • empCov r)

/-- `N_h(n, δ) = 80(√(2n) + √(2 log(2/δ)))²` (S109), (S123). -/
noncomputable def NhBound (n : ℕ) (δ : ℝ) : ℝ :=
  80 * (Real.sqrt (2 * n) + Real.sqrt (2 * Real.log (2 / δ))) ^ 2

/-- `N_t(n, ε, δ) = ((21.5/ε) n (√(2n) + √(2 log(2/δ))))²` (S124). -/
noncomputable def NtBound (n : ℕ) (ε δ : ℝ) : ℝ :=
  ((21.5 / ε) * n * (Real.sqrt (2 * n) + Real.sqrt (2 * Real.log (2 / δ)))) ^ 2

/-- `k = ⌈log₂ log₂ ‖V⁻¹‖∞⌉` (S122), with `k = 0` when the double logarithm is `≤ 0`
(i.e. `‖V⁻¹‖∞ ≤ 2`). -/
noncomputable def kRounds {n : ℕ} (V : OscillatorCovariance (Fin n)) : ℕ :=
  Int.toNat ⌈Real.logb 2 (Real.logb 2 (AgnGaussTomo.opNorm V⁻¹))⌉

/-- The mean energy `Tr[Ê_n ρ(V, m)] = Tr V/4 + ‖m‖₂²/2` (S17). -/
noncomputable def meanEnergy {n : ℕ} (V : OscillatorCovariance (Fin n))
    (m : InterleavedQuadrature (Fin n) → ℝ) : ℝ :=
  V.trace / 4 + (∑ a, m a ^ 2) / 2

/-- "With probability at least `p` under `P`, `Q` holds": some measurable event of
`P`-probability at least `p` is contained in `{ω | Q ω}`. -/
def WithProbAtLeast {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ) (Q : Ω → Prop) :
    Prop :=
  ∃ E : Set Ω, MeasurableSet E ∧ ENNReal.ofReal p ≤ P E ∧ ∀ ω ∈ E, Q ω

end GaussEITomo


