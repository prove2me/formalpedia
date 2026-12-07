-- Prove2me | Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup
-- name    : LossyGBS_Setup
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:59.385796+00:00
-- url     : https://prove2.me/theorems/ef4b2fde-637c-5d8a-b455-86ed90abaf72
-- title:
--   Lossy GBS setup: squeezing constants, realification, $K_0$, the target $P_{\eta,V}$, P-classical count laws and the pair family $V_N$
-- statement:
--   **Setup.** There are $N$ squeezed vacuum inputs with common squeezing $r>0$ and $M-N$ vacuum inputs, $N\le M$. The occupied columns of the passive interferometer form an isometry $V\in\mathbb C^{M\times N}$, $V^\dagger V=I_N$; uniform pure loss with survival probability $\eta\in[0,1]$ acts on every input. Write
--   $$n_0=\sinh^2 r,\qquad m_0=\sinh r\cosh r,\qquad p_r=n_0+m_0,\qquad d_r=m_0-n_0 .$$
--
--   1. **Quadratures and covariances.** Quadratures are ordered $(q_1,\dots,q_M,p_1,\dots,p_M)$ and the vacuum covariance is $I/2$. A covariance is written $\Sigma=I/2+K$.
--   2. **Realification.** $O=\begin{pmatrix}\Re V&-\Im V\\ \Im V&\Re V\end{pmatrix}\in\mathbb R^{2M\times 2N}$, $P=OO^T$ (the projector onto the occupied covariance subspace), and $\Pi_i$ is the projector onto the two quadratures $q_i,p_i$ of output $i$.
--   3. **Initial covariance.** $K_0=\eta\,O\,\mathrm{diag}(p_rI_N,-d_rI_N)\,O^T$. For source-dependent squeezing $r_k\ge0$ and survival $\eta_k$, $K_0=O\,\mathrm{diag}(\eta_kp_{r_k},-\eta_kd_{r_k})\,O^T$.
--   4. **Target.** $P_{\eta,V}(n)=\langle n|\rho|n\rangle$, $n\in\mathbb N^M$, where $\rho$ is the centered Gaussian state on $\ell^2(\mathbb N^M)$ with covariance $I/2+K_0$, the state of the lossy squeezed inputs after the interferometer.
--   5. **Total variation.** $\mathrm{TV}(P,Q)=\tfrac12\sum_n|P(n)-Q(n)|$.
--   6. **Classical light.** For a Borel probability measure $\mu$ on $\mathbb C^M$, the P-classical state $\sigma=\int\mu(d\alpha)\,|\alpha\rangle\langle\alpha|$ has PNR law
--   $$Q_\sigma(n)=\int\prod_i e^{-|\alpha_i|^2}\frac{|\alpha_i|^{2n_i}}{n_i!}\,\mu(d\alpha).$$
--   7. **Pair family.** For even $N$, $V_N$ sends inputs $2a-1,2a$ through the beam splitter $2^{-1/2}\begin{pmatrix}1&i\\1&-i\end{pmatrix}$ onto outputs $2a-1,2a$; the other $M-N$ outputs carry vacuum.
--   8. **Pair constants** (Eq. (S1)): $D_\eta=1+n_0(2\eta-\eta^2)$, $\beta=n_0\eta(1-\eta)/D_\eta$, $\kappa=n_0\eta^2/D_\eta$, $A=(2\beta^2+\kappa)/D_\eta$, $B=2\beta^2/D_\eta$, $\Delta=\tfrac12(\sqrt A-\sqrt B)^2$, and $c_r=[\sqrt{2n_0^2+n_0}-\sqrt2\,n_0]^2/(8(1+n_0)^3)$.
--
--   These objects are shared by every statement of the mission: the target law, the TV distance, and the classical-light references of Theorem 1.
--
--   **Formalization Note** The Fock-space layer is the published one: density operators `State` (Dependency50.P33) on occupation labels `Occupation (Fin M) = Fin M → ℕ` (Claimed50.P47), and the Gaussian predicate `BosonicLearn.IsGaussianState` (grouped order, vacuum $I/2$). `gaussState S` picks the Gaussian state with covariance $S$ (unique when it exists). Indices are 0-based: pair $a$ occupies outputs $2a,2a+1$. `tvDist` takes values in $[0,\infty]$.
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, p. 1 (setup, Eq. (1)), p. 2 (Eq. (2), Theorem 1 pair family), p. 3 (Eq. (8)); SM p. 1 (PDF 7: conventions, Eq. (S1)), p. 2 (PDF 8: Eq. (S5)), p. 5 (PDF 11: Sec. SIII A)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState

/-!
# Lossy Gaussian boson sampling: setup, target law, classical light

Youngrong Lim, *Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root
Regime*, arXiv:2610.06526v1: main text p. 1 (setup, Eq. (1)), p. 2 (Eq. (2), the pair family of
Theorem 1), p. 3 (Eq. (8)); Supplemental Material p. 1 (PDF 7: conventions, Eq. (S1)), p. 2
(PDF 8: Eq. (S5)).

* `n0 r = sinh² r`, `m0 r = sinh r cosh r`, `pr r = n0 + m0`, `dr r = m0 − n0` (SM p. 1, PDF 7).
* Quadratures of `M` modes are indexed by `Fin M ⊕ Fin M` in the grouped order
  `(q₁,…,q_M,p₁,…,p_M)`: `Sum.inl i` is `q_i`, `Sum.inr i` is `p_i`; covariances use the vacuum
  convention `Σ_vac = I/2` (SM p. 1, PDF 7).  This is the convention of the published predicate
  `BosonicLearn.IsGaussianState`.
* `realify V = O = [[ℜV, −ℑV], [ℑV, ℜV]]`, `occProj V = P = O Oᵀ`, `modeProj i = Π_i`,
  `initialCov r η V = K₀ = η O diag(p_r I_N, −d_r I_N) Oᵀ` (Eq. (8), (S5)).
* `gaussState S` is the (unique) centered Gaussian density operator on `ℓ²(ℕ^M)` with covariance
  `S`; `countLaw ρ n = ⟨n|ρ|n⟩` is its photon-number (PNR) law, and
  `targetLaw r η V = P_{η,V}` is the PNR law of the centered Gaussian state with covariance
  `I/2 + K₀` (Eq. (8)).
* `tvDist P Q = ½ ∑ₙ |P(n) − Q(n)|`, valued in `[0, ∞]`.
* `classicalLaw μ = Q_σ`, the PNR law of the P-classical state `σ = ∫ µ(dα) |α⟩⟨α|` (Eq. (2)).
* `pairIsometry M N = V_N` (Theorem 1, p. 2).
-/

noncomputable section

open scoped ENNReal Matrix
open MeasureTheory

namespace LossyGBS

attribute [local instance] Classical.propDecidable

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

/-- Quadrature labels of `M` modes, grouped order: `Sum.inl i = q_i`, `Sum.inr i = p_i`. -/
abbrev Quad (M : ℕ) := Fin M ⊕ Fin M

/-- Real `2M × 2M` matrices on the quadratures (covariances and their perturbations). -/
abbrev Cov (M : ℕ) := Matrix (Quad M) (Quad M) ℝ

/-- `n₀ = sinh² r`, the mean photon number of one squeezed vacuum (Eq. (1), p. 1). -/
def n0 (r : ℝ) : ℝ := Real.sinh r ^ 2

/-- `m₀ = sinh r cosh r` (p. 3; SM p. 1, PDF 7). -/
def m0 (r : ℝ) : ℝ := Real.sinh r * Real.cosh r

/-- `p_r = n₀ + m₀` (SM p. 1, PDF 7). -/
def pr (r : ℝ) : ℝ := n0 r + m0 r

/-- `d_r = m₀ − n₀` (SM p. 1, PDF 7). -/
def dr (r : ℝ) : ℝ := m0 r - n0 r

/-- `V ∈ ℂ^{M×N}` is an isometry, `V†V = I_N` (p. 1). -/
def IsIsometry {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℂ) : Prop := Vᴴ * V = 1

/-- The realification `O = [[ℜV, −ℑV], [ℑV, ℜV]] ∈ ℝ^{2M×2N}` of `V` (Eq. (S5), SM p. 2, PDF 8),
in the grouped quadrature order. -/
def realify {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℂ) : Matrix (Quad M) (Quad N) ℝ :=
  Matrix.fromBlocks (V.map Complex.re) (-(V.map Complex.im)) (V.map Complex.im) (V.map Complex.re)

/-- `P = O Oᵀ`, the projector onto the occupied covariance subspace (Eq. (S5), (11)). -/
def occProj {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℂ) : Cov M :=
  realify V * (realify V)ᵀ

/-- `Π_i`, the projector onto the two quadratures `q_i, p_i` of output `i` (Eq. (9)). -/
def modeProj {M : ℕ} (i : Fin M) : Cov M :=
  Matrix.diagonal (fun a => if a = Sum.inl i ∨ a = Sum.inr i then 1 else 0)

/-- The vacuum covariance `I/2` (SM p. 1, PDF 7). -/
def vacCov (M : ℕ) : Cov M := (1 / 2 : ℝ) • (1 : Cov M)

/-- `diag(p_r I_N, −d_r I_N)` in the grouped order. -/
def squeezeDiag (N : ℕ) (r : ℝ) : Cov N :=
  Matrix.diagonal (Sum.elim (fun _ => pr r) (fun _ => -dr r))

/-- `K₀ = η O diag(p_r I_N, −d_r I_N) Oᵀ`, the covariance perturbation of the lossy GBS state after
loss and interference: `Σ₀ = I/2 + K₀` (Eq. (8), p. 3; Eq. (S5)). -/
def initialCov {M N : ℕ} (r η : ℝ) (V : Matrix (Fin M) (Fin N) ℂ) : Cov M :=
  η • (realify V * squeezeDiag N r * (realify V)ᵀ)

/-- `K₀` for source-dependent squeezing `r_k ≥ 0` and survival probabilities `η_k` (Sec. SIII A,
SM p. 5, PDF 11): `K₀ = O diag(η_k p_{r_k}, −η_k d_{r_k}) Oᵀ`; a source with `r_k = 0` is vacuum. -/
def initialCovNU {M N : ℕ} (r η : Fin N → ℝ) (V : Matrix (Fin M) (Fin N) ℂ) : Cov M :=
  realify V * Matrix.diagonal (Sum.elim (fun k => η k * pr (r k)) (fun k => -(η k * dr (r k)))) *
    (realify V)ᵀ

/-- The centered Gaussian density operator on `ℓ²(ℕ^M)` with covariance `S` (grouped order, vacuum
`I/2`), as a coefficient matrix in the Fock basis.  A Gaussian state is determined by its
characteristic function, so the choice is unique; the value `0` (never a density operator) is
returned only if no such state exists. -/
def gaussState {M : ℕ} (S : Cov M) : Matrix (Occupation (Fin M)) (Occupation (Fin M)) ℂ :=
  if h : ∃ ρ : State (Occupation (Fin M)), BosonicLearn.IsGaussianState ρ 0 S then
    h.choose.coefficients
  else 0

/-- The photon-number-resolving (PNR) law of an operator `ρ` on `ℓ²(ℕ^M)`:
`n ↦ ⟨n|ρ|n⟩` on `ℕ^M`. -/
def countLaw {M : ℕ} (ρ : Matrix (Occupation (Fin M)) (Occupation (Fin M)) ℂ) :
    (Fin M → ℕ) → ℝ :=
  fun n => (ρ n n).re

/-- The target `P_{η,V}`: the PNR distribution on `ℕ^M` of `N` squeezed vacua of squeezing `r` and
`M − N` vacua after uniform loss `η` and the passive isometry `V`, i.e. of the centered Gaussian
state with covariance `I/2 + K₀` (Eq. (8), p. 3; SM Eq. (S5)). -/
def targetLaw {M N : ℕ} (r η : ℝ) (V : Matrix (Fin M) (Fin N) ℂ) : (Fin M → ℕ) → ℝ :=
  countLaw (gaussState (vacCov M + initialCov r η V))

/-- Total variation distance `TV(P, Q) = ½ ∑ₙ |P(n) − Q(n)|` (p. 1; SM p. 1), valued in `[0, ∞]`
so that no summability side condition can make it vanish. -/
def tvDist {α : Type*} (P Q : α → ℝ) : ℝ≥0∞ :=
  (∑' n, ENNReal.ofReal |P n - Q n|) / 2

/-- The Poisson weight `e^{−x} x^k / k!`. -/
def poissonWeight (x : ℝ) (k : ℕ) : ℝ := Real.exp (-x) * x ^ k / (k.factorial : ℝ)

/-- The PNR law `Q_σ` of the P-classical state `σ = ∫ µ(dα) |α⟩⟨α| ∈ C_M` (Eq. (2), p. 2): the
mixture under `µ` of products of Poisson laws with intensities `|α_i|²`,
`Q_σ(n) = ∫ ∏ᵢ e^{−|αᵢ|²} |αᵢ|^{2nᵢ}/nᵢ! µ(dα)`.  The measure `µ` is an arbitrary Borel probability
measure on `ℂ^M`. -/
def classicalLaw {M : ℕ} (μ : Measure (Fin M → ℂ)) : (Fin M → ℕ) → ℝ :=
  fun n => ∫ α, ∏ i, poissonWeight (‖α i‖ ^ 2) (n i) ∂μ

/-- The two-mode marginal `(j, l) ↦ Pr(n_i = j, n_k = l)` of a law on `ℕ^M`. -/
def twoModeMarginal {M : ℕ} (Q : (Fin M → ℕ) → ℝ) (i k : Fin M) (j l : ℕ) : ℝ :=
  ∑' n : Fin M → ℕ, if n i = j ∧ n k = l then Q n else 0

/-- The pair isometry `V_N ∈ ℂ^{M×N}` of Theorem 1 (p. 2; SM p. 1, PDF 7), `N` even, `M ≥ N`:
inputs `2a, 2a+1` (0-based) pass through the beam splitter `2^{−1/2} (1 i; 1 −i)` onto outputs
`2a, 2a+1`; the other `M − N` outputs carry vacuum.  Column `2a` is `2^{−1/2}(e_{2a} + e_{2a+1})`
and column `2a+1` is `2^{−1/2}(i e_{2a} − i e_{2a+1})`. -/
def pairIsometry (M N : ℕ) : Matrix (Fin M) (Fin N) ℂ :=
  fun i j =>
    if i.val / 2 = j.val / 2 then
      (if j.val % 2 = 0 then (1 : ℂ) else if i.val % 2 = 0 then Complex.I else -Complex.I) /
        (Real.sqrt 2 : ℂ)
    else 0

/-- `D_η = 1 + n₀(2η − η²)` (Eq. (S1), SM p. 1, PDF 7). -/
def pairD (r η : ℝ) : ℝ := 1 + n0 r * (2 * η - η ^ 2)

/-- `β = n₀η(1 − η)/D_η` (Eq. (S1)). -/
def pairBeta (r η : ℝ) : ℝ := n0 r * η * (1 - η) / pairD r η

/-- `κ = n₀η²/D_η` (Eq. (S1)). -/
def pairKappa (r η : ℝ) : ℝ := n0 r * η ^ 2 / pairD r η

/-- `A = p₁₁ = (2β² + κ)/D_η` (SM p. 1, PDF 7). -/
def pairA (r η : ℝ) : ℝ := (2 * pairBeta r η ^ 2 + pairKappa r η) / pairD r η

/-- `B = p₂₀ + p₀₂ = 2β²/D_η` (SM p. 1, PDF 7). -/
def pairB (r η : ℝ) : ℝ := 2 * pairBeta r η ^ 2 / pairD r η

/-- `∆ = ½(√A − √B)²` (p. 2; Eq. (S2)). -/
def pairDelta (r η : ℝ) : ℝ := (Real.sqrt (pairA r η) - Real.sqrt (pairB r η)) ^ 2 / 2

/-- `c_r = [√(2n₀² + n₀) − √2 n₀]² / (8(1 + n₀)³)` (Eq. (3), (S4)). -/
def cr (r : ℝ) : ℝ :=
  (Real.sqrt (2 * n0 r ^ 2 + n0 r) - Real.sqrt 2 * n0 r) ^ 2 / (8 * (1 + n0 r) ^ 3)

end LossyGBS


