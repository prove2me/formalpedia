-- Prove2me | Definitions.hex_8e.hex_92.Def_EthierKurtz_SMI_Canon
-- name    : EthierKurtz_SMI_Canon
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T14:30:05.088192+00:00
-- url     : https://prove2.me/theorems/8e926312-41c2-4c5f-b173-3e03e4d05505
-- title:
--   Canonical-coordinate hypotheses, long-run variance and partial-sum process for stationary mixing sequences
-- statement:
--   Three auxiliary objects for a probability measure $\mu$ on the canonical path space $\mathbb R^{\mathbb Z}$ with coordinates $(x_k)_{k\in\mathbb Z}$.
--
--   1. `CanonHyp μ δ` collects the hypotheses of Theorem 3.1 of Ethier–Kurtz, Chapter 7: $\mu$ is invariant under the shift $(x_k)\mapsto(x_{k+1})$, every coordinate is centered, $\delta>0$, every coordinate lies in $L^{2+\delta}(\mu)$, and with $p=\frac{2+\delta}{1+\delta}$
--   $$\sum_{m=0}^{\infty}\varphi_p(m)^{\delta/(1+\delta)}<\infty ,$$
--   where $\varphi_p$ is the $L^p$ mixing coefficient `stationaryLpMixing` between $\sigma(x_k:k\le0)$ and $\sigma(x_k:k\ge m)$.
--
--   2. `canonVar μ` is the long-run variance
--   $$\sigma^2=E_\mu[x_0^2]+2\sum_{l\ge1}E_\mu[x_0x_l].$$
--
--   3. `canonX n t` is the scaled partial-sum process
--   $$X_n(t)=\frac1{\sqrt{n+1}}\sum_{k=1}^{\lfloor (n+1)t\rfloor}x_k ,\qquad t\ge0 .$$
--
--   These names shorten the statements of the lemmas into which the canonical form of Theorem 3.1 is decomposed.
--
--   **Formalization Note** The series in `canonVar` is a `tsum`; it is meaningful because the covariances are summable under `CanonHyp` (lemma `EthierKurtz.SMI.canon_cov`).
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Ch. 7, Sec. 3, Theorem 3.1 and (3.2), pp. 350–351

import Definitions.hex_03.hex_f0.Def_EthierKurtz_stationaryLpMixing

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI

/-- The hypotheses of Ethier–Kurtz Ch. 7, Theorem 3.1 for a law `μ` on the canonical path
space `ℤ → ℝ` (coordinates `x k`): shift invariance, centering, a `2 + δ` moment and
summability of the `L^p` mixing coefficients, `p = (2 + δ) / (1 + δ)`. -/
def CanonHyp (μ : Measure (ℤ → ℝ)) (δ : ℝ) : Prop :=
  Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ ∧
  (∀ k, ∫ x, x k ∂μ = 0) ∧ 0 < δ ∧
  (∀ k, MemLp (fun x : ℤ → ℝ => x k) (ENNReal.ofReal (2 + δ)) μ) ∧
  (∑' m : ℕ, (stationaryLpMixing μ (fun k (x : ℤ → ℝ) => x k) ((2 + δ) / (1 + δ)) m) ^
        (δ / (1 + δ))) < ∞

/-- The long-run variance `E[x₀²] + 2 ∑_{l ≥ 1} E[x₀ x_l]` (the series is summable under
`CanonHyp`). -/
noncomputable def canonVar (μ : Measure (ℤ → ℝ)) : ℝ :=
  (∫ x, (x 0) ^ 2 ∂μ) + 2 * ∑' l : ℕ, ∫ x, x 0 * x ((l : ℤ) + 1) ∂μ

/-- The scaled partial-sum process `(n+1)^{-1/2} ∑_{k=1}^{⌊(n+1)t⌋} x_k` in canonical
coordinates. -/
noncomputable def canonX (n : ℕ) (t : ℝ≥0) (x : ℤ → ℝ) : ℝ :=
  (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ *
    ∑ k ∈ Finset.range ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊, x ((k : ℤ) + 1)

end EthierKurtz.SMI


