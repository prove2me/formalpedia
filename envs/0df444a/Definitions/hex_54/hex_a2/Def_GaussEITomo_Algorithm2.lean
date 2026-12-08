-- Prove2me | Definitions.hex_54.hex_a2.Def_GaussEITomo_Algorithm2
-- name    : GaussEITomo_Algorithm2
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:01.912972+00:00
-- url     : https://prove2.me/theorems/54a27cf7-7225-5db5-b11b-5bcd5b02880a
-- title:
--   Algorithm 2: adaptive unsqueezing followed by heterodyne tomography, as a random procedure
-- statement:
--   Algorithm 2 (p. 4) on copies of $\rho=\rho(V,m)$ with failure probability $\delta$: $\hat S\leftarrow\mathbb 1$; for $i=1,\dots,k$: heterodyne tomography (Algorithm 1) with $N_h$ copies of $U_{\hat S}\rho U_{\hat S}^\dagger$ and failure parameter $\delta/(2(k+1))$ gives $\hat V$; take a Williamson decomposition $\hat V=\hat S_i\hat D_i\hat S_i^{\mathsf T}$ and set $\hat S\leftarrow\hat S_i^{-1}\hat S$; finally heterodyne tomography with $N_t$ copies of $U_{\hat S}\rho U_{\hat S}^\dagger$ and failure parameter $\delta/2$ gives $(\hat m,\hat V)$; return $(\hat S^{-1}\hat m,\hat S^{-1}\hat V\hat S^{-\mathsf T})$.
--
--   The procedure is modelled by its outcome laws: $U_{\hat S}\rho(V,m)U_{\hat S}^\dagger=\rho(\hat SV\hat S^{\mathsf T},\hat Sm)$ and heterodyne outcomes of $\rho(W,t)$ are $N(t,(W+\mathbb 1)/2)$ (S26), so a round's outcomes are $r_j=\hat Sm+((\hat SV\hat S^{\mathsf T}+\mathbb 1)/2)^{1/2}w_j$ with independent standard Gaussian vectors $w_j$; conditionally on the earlier rounds they are i.i.d. $N(\hat Sm,(\hat SV\hat S^{\mathsf T}+\mathbb 1)/2)$. The Williamson decomposition is chosen by a function $W$ ($\hat S_i=W(\hat V)$).
--
--   **Formalization Note** The estimators read only the outcomes; $V$ and $m$ enter only through the outcome laws.
-- source:
--   Bittel, Mele, Eisert, Mele, Energy-independent tomography of Gaussian states, arXiv:2508.14979v2, Algorithm 2, p. 4; Theorem 14 and its proof, pp. 27-29

import Mathlib
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_97.hex_52.Def_GaussEITomo_Sampling

open MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature OscillatorCovariance)

namespace GaussEITomo

/-!
# Algorithm 2: adaptive unsqueezing followed by heterodyne tomography

Bittel, Mele, Eisert, Mele, *Energy-independent tomography of Gaussian states*,
arXiv:2508.14979v2, Algorithm 2, p. 4, and Theorem 14 with its proof, pp. 27-29.

Algorithm 2 (input `k N_h + N_t` copies of `ρ = ρ(V, m)`, failure probability `δ`):
`Ŝ ← 𝟙`; for `i ∈ [k]`: `(m̂, V̂) ← HeterodyneTomography(N_h, U_Ŝ ρ U_Ŝ†, δ/(2(k+1)))`,
`(D̂_i, Ŝ_i) ← Williamson(V̂)`, `Ŝ ← Ŝ_i⁻¹ Ŝ`; then
`(m̂, V̂) ← HeterodyneTomography(N_t, U_Ŝ ρ U_Ŝ†, δ/2)`; return `Ŝ⁻¹ m̂`, `Ŝ⁻¹ V̂ Ŝ⁻ᵀ`.

The random procedure is modelled by its outcome laws. `U_Ŝ ρ(V, m) U_Ŝ† = ρ(ŜVŜᵀ, Ŝm)` (p. 14),
and heterodyne detection of `ρ(W, t)` gives `r ∼ N(t, (W + 𝟙)/2)` (S26). Given the earlier rounds
(hence `Ŝ`), the `N` outcomes of a round are i.i.d. `N(Ŝm, (ŜVŜᵀ + 𝟙)/2)`; this is realised as
`r_j = Ŝm + ((ŜVŜᵀ + 𝟙)/2)^{1/2} w_j` from independent standard Gaussian vectors `w_j`
(the construction of Mathlib's `multivariateGaussian`), so the joint law of all rounds is the
adaptive (conditionally i.i.d.) law of the protocol.

* `Alg2Noise n k Nh Nt` — the independent standard Gaussian noise: `k` rounds of `Nh` vectors in
  `ℝ²ⁿ` and a final batch of `Nt` vectors; `alg2NoiseLaw` — its law (all coordinates i.i.d. `N(0,1)`).
* `hetOutcomes V m S w` — the heterodyne outcomes of `U_S ρ(V, m) U_S†` driven by the noise `w`.
* `unsqueezeS n W V m δh ω i` — the accumulated unsqueezing `Ŝ` after `i` rounds, where
  `W V̂` is the symplectic factor `Ŝ_i` of the chosen Williamson decomposition of `V̂`.
* `alg2Output n δ k W V m ω` — the returned pair `(Ŝ⁻¹ m̂, Ŝ⁻¹ V̂ Ŝ⁻ᵀ)`.

**Formalization Note.** The protocol only reads the outcomes `r`; `V` and `m` enter the
definitions only through the outcome laws (they are the unknown state's moments). The rounds use
`δ/(2(k+1))` and the final stage `δ/2` as failure parameters of Algorithm 1 (`hetEstimate`), as
printed. The Williamson choice `W` is an arbitrary function; theorems assume that `W V̂` is the
symplectic factor of a Williamson decomposition of `V̂` whenever `V̂` is symmetric positive
definite.
-/

/-- The noise of Algorithm 2: `k` rounds of `Nh` standard Gaussian vectors and `Nt` final ones. -/
abbrev Alg2Noise (n k Nh Nt : ℕ) :=
  (Fin k → Fin Nh → InterleavedQuadrature (Fin n) → ℝ) × (Fin Nt → InterleavedQuadrature (Fin n) → ℝ)

/-- The law of the noise: every coordinate i.i.d. standard normal. -/
noncomputable def alg2NoiseLaw (n k Nh Nt : ℕ) : Measure (Alg2Noise n k Nh Nt) :=
  (Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin Nh =>
      Measure.pi fun _ : InterleavedQuadrature (Fin n) => gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin Nt => Measure.pi fun _ : InterleavedQuadrature (Fin n) =>
      gaussianReal 0 1)

/-- Heterodyne outcomes of `U_S ρ(V, m) U_S† = ρ(SVSᵀ, Sm)` from standard Gaussian noise:
`r_j = S m + ((S V Sᵀ + 𝟙)/2)^{1/2} w_j`, i.e. i.i.d. `N(Sm, (SVSᵀ + 𝟙)/2)` (S26). -/
noncomputable def hetOutcomes {n N : ℕ} (V : OscillatorCovariance (Fin n))
    (m : InterleavedQuadrature (Fin n) → ℝ) (S : OscillatorCovariance (Fin n))
    (w : Fin N → InterleavedQuadrature (Fin n) → ℝ) : Fin N → InterleavedQuadrature (Fin n) → ℝ :=
  fun j => S.mulVec m + (CFC.sqrt ((1 / 2 : ℝ) • (S * V * S.transpose + 1))).mulVec (w j)

/-- The accumulated unsqueezing `Ŝ` of Algorithm 2 after `i` rounds (`Ŝ ← Ŝ_i⁻¹ Ŝ`, with `Ŝ_i = W V̂`
from the round's heterodyne estimate `V̂` at failure parameter `δh`); constant after round `k`. -/
noncomputable def unsqueezeS (n : ℕ) (W : OscillatorCovariance (Fin n) → OscillatorCovariance (Fin n))
    (V : OscillatorCovariance (Fin n)) (m : InterleavedQuadrature (Fin n) → ℝ) (δh : ℝ)
    {k Nh : ℕ} (ω : Fin k → Fin Nh → InterleavedQuadrature (Fin n) → ℝ) :
    ℕ → OscillatorCovariance (Fin n)
  | 0 => 1
  | i + 1 =>
    if h : i < k then
      (W (hetEstimate n δh (hetOutcomes V m (unsqueezeS n W V m δh ω i) (ω ⟨i, h⟩))).2)⁻¹ *
        unsqueezeS n W V m δh ω i
    else unsqueezeS n W V m δh ω i

/-- The output `(Ŝ⁻¹ m̂, Ŝ⁻¹ V̂ Ŝ⁻ᵀ)` of Algorithm 2 with `k` rounds and failure probability `δ`:
rounds at failure parameter `δ/(2(k+1))`, final heterodyne tomography at `δ/2`. -/
noncomputable def alg2Output (n : ℕ) (δ : ℝ) (k : ℕ) {Nh Nt : ℕ}
    (W : OscillatorCovariance (Fin n) → OscillatorCovariance (Fin n))
    (V : OscillatorCovariance (Fin n)) (m : InterleavedQuadrature (Fin n) → ℝ)
    (ω : Alg2Noise n k Nh Nt) :
    (InterleavedQuadrature (Fin n) → ℝ) × OscillatorCovariance (Fin n) :=
  let S := unsqueezeS n W V m (δ / (2 * (k + 1))) ω.1 k
  let est := hetEstimate n (δ / 2) (hetOutcomes V m S ω.2)
  (S⁻¹.mulVec est.1, S⁻¹ * est.2 * S⁻¹.transpose)

end GaussEITomo


