-- Prove2me | Definitions.hex_ca.hex_2d.Def_CVShadowTomo_Estimators
-- name    : CVShadowTomo_Estimators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:41:31.805714+00:00
-- url     : https://prove2.me/theorems/ca2de38f-29c4-5afa-b18d-ded277d1aad4
-- title:
--   Homodyne and heterodyne estimators, $\sigma_A^{(N)}(M)$, $\Sigma_r^{(\alpha)}(M)$ (85), $\tilde\Sigma_r^{(\alpha)}(M,R)$, $M$ of (87), (101), sample bounds, $S(\rho_A)$, $H^{(d)}$, $\epsilon'$
-- statement:
--   Rounds are applied to independent copies of $\rho$; $\sigma_A^{(N)}(M)=\frac1N\sum_{i=1}^N\hat\rho_A^{(i)}(M)$ is a matrix on $\operatorname{span}\{|\mathbf n\rangle:\mathbf n\in\{0..M\}^A\}$, embedded (zero elsewhere) in the operators on the modes of $A$.
--
--   - $E_r^{(s)}=\max_{|A|\le r}\operatorname{Tr}(\rho_AH_A^s)\in[0,\infty]$, $H_A=I+N_A$.
--   - **Homodyne** (Section V-A). Angles $\theta_j$ independent uniform on $[-\pi,\pi]$, $S_j=R_{\theta_j}$. The outcome $q\in\mathbb R^m$ has a law $\kappa(\theta)$ with $\mathbb E[e^{i\sum_jt_jq_j}]=\chi_\rho(\sum_jt_jS_j(1,0)^\intercal)$ for all $t$ (the commuting quadratures $Q_j$ with $e^{-iyQ_j}=\mathcal D(-yS_j(1,0)^\intercal)$, which (84) reads off). Estimator (84) with phase $e^{-iyq_j}$: $\hat\rho_j(M)_{n_1,n_2}=\tfrac12\int_{\mathbb R}dy\,|y|e^{-iyq_j}\chi_{|n_2\rangle\langle n_1|}(S_j(y,0)^\intercal)$ and $\hat\rho_A(M)=\bigotimes_{j\in A}\sum_{n_1,n_2=0}^M\hat\rho_j(M)_{n_1,n_2}|n_1\rangle\langle n_2|$. Generalized Laguerre polynomials (33). $\Sigma_r^{(\alpha)}(M)$ is the operator norm of the $(M+1)^r\times(M+1)^r$ matrix (85) with entries $((1+|\mathbf n_1|)(1+|\mathbf n_2|))^{\alpha/2}\prod_{j=1}^r\sqrt{n_2(j)!/n_1(j)!}\int_{\mathbb R}dy\,|\sqrt\pi y|^{1+M_j-m_j}e^{-|y|^2/(8\pi)}|L_{M_j}^{(M_j-m_j)}(\pi|y|^2)|$. $M=\lceil(4E_r^{(n)}/\epsilon)^{2/(n-\alpha)}\rceil$ (87).
--   - **Heterodyne** (Section V-B). Outcome $x\in\mathbb R^{2m}$ with density $\langle x|\rho|x\rangle/(2\pi)^m$. $\hat\rho(\tilde Z_{\mathbf n_2\mathbf n_1})=\int_{\mathbb R^{2r}}\tilde\chi_{\mathbf n_2\mathbf n_1}(u)\big(e^{\frac14\|u\|^2-iu^\intercal\Omega x_A}\big)^*\frac{d^{2r}u}{(2\pi)^r}$ and $\hat\rho_A(M)=\sum_{\mathbf n_1,\mathbf n_2\in\{0..M\}^{|A|}}\hat\rho(\tilde Z_{\mathbf n_2\mathbf n_1})|\mathbf n_1\rangle\langle\mathbf n_2|$. $\tilde\Sigma_r^{(\alpha)}(M,R)=\|K_r(M,R)\|_\infty$, $K_r(M,R)_{\mathbf n_1,\mathbf n_2}=((1+|\mathbf n_1|)(1+|\mathbf n_2|))^{\alpha/2}\int_{|u|\le R}|\tilde\chi_{\mathbf n_2\mathbf n_1}(u)|e^{\frac14\|u\|^2}\frac{d^{2r}u}{(2\pi)^r}$. $M$ of (101) is the least element of $\{M'\in\mathbb N:\eta^2>2M'^2,\ 2(1+M')^{(\alpha-n)/2}E_r^{(n)}+\delta_0(\eta,M',\alpha/2,r)\le\epsilon/2\}$.
--   - The sample bounds: $\frac{(M+1)^{2r}}{3\epsilon^2}\{24\Sigma^2+4(\Sigma+E_r^{(\alpha)})\epsilon\}\log(c/\delta)$ with $c=2[m(M+1)]^r$ (86) or $c=2L(M+1)^r$ (89); for heterodyne $\frac{(M+1)^{2r}}{3\epsilon^2}\log(c/\delta)[24\tilde\Sigma^2+4(\tilde\Sigma+E_r^{(\alpha)}+\delta_0(\eta,M,\alpha/2,r))\epsilon]$ (102), (104). $\operatorname{Tr}[O_jX]$ for $O_j=H^{\alpha/2}B_jH^{\alpha/2}$ is $\operatorname{Tr}[B_jH^{\alpha/2}XH^{\alpha/2}]$.
--   - **Entropy** (Section VI): $S(X)=-\operatorname{Tr}X\ln X\in[0,\infty]$ (published, nats); $H^{(d)}(\sigma)=-\operatorname{Tr}(\sigma-P_M)+\sum_{k=2}^d\operatorname{Tr}[(P_M-\sigma)^k]/(k(k-1))$ on the truncated space; $\epsilon'=\frac{\epsilon^2}{12(M+1)^re}2^{-4(M+1)^r/\epsilon}$.
--
--   **Formalization Note** Three conventions differ from the printed formulas and are declared in the theorem items that use them: the homodyne estimator carries a factor $\tfrac12$ in front of the printed integral over $y\in\mathbb R$ (without it the estimator has mean $2^{|A|}\mathcal P_M(\rho_A)$); the heterodyne estimate pairs $\tilde\chi$ with the complex conjugate of the shadow's characteristic function, as the general definition (67)/(69) does (without it the mean is the parity-flipped $\tilde{\mathcal P}_M$); and the heterodyne POVM is $|x\rangle\langle x|\,d^{2m}x/(2\pi)^m$ (the printed $(2\pi)^{-m/2}$ of (11), (96) is not normalized, cf. (24), (43)). The homodyne outcome is modelled by its characteristic function because the paper defines it only as a limit; the integral in (85) is over $y\in\mathbb R$ as printed.
-- source:
--   S. Becker, N. Datta, L. Lami and C. Rouzé, Classical shadow tomography for continuous variables quantum systems, arXiv:2211.07578v2, Section V, pp. 12-16, Eqs. (81)-(105); Section VI, pp. 16-17

import Mathlib
import Definitions.hex_bb.hex_e7.Def_CVShadowTomo_Truncation
import Definitions.hex_77.hex_22.Def_QAlgorithms_Papers_Independent_Frontier18_P07

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace CVShadowTomo

/-!
# Homodyne and heterodyne shadow estimators, their norm constants, and the entropy estimator

Becker, Datta, Lami, Rouzé, arXiv:2211.07578v2, Section V (pp. 12-16), Eqs. (81)-(105), and
Section VI (pp. 16-18).

Every round of a protocol is applied to one copy of the `m`-mode state `ρ`; `N` rounds are
independent (`Measure.pi`), and `σ_A^{(N)}(M) = (1/N) Σ_i ρ̂_A^{(i)}(M)` is the empirical average
of the truncated estimators, a matrix on `span{|n⟩ : n ∈ {0..M}^A}` embedded in the operators on
the modes of `A`.
-/

open QAlgorithms.Papers.Independent.Frontier18.P07 (extendedEntropyNats)

/-! ## Moments of the reduced states -/

/-- `E_r^{(s)} = max_{|A| ≤ r} Tr(ρ_A H_A^s)` in `[0, ∞]`, `H_A = I + N_A` on the modes of `A`
(Theorems 9, 11; p. 13). -/
def momentMax {m : ℕ} (ρ : Op (Fin m)) (r : ℕ) (s : ℝ) : ℝ≥0∞ :=
  ⨆ (A : Finset (Fin m)) (_ : A.card ≤ r), moment (reduce A ρ) s

/-! ## Truncated estimators as finite matrices -/

/-- Labels `n ∈ {0, …, M}^ι` of the truncated Fock space. -/
abbrev Box (ι : Type) (M : ℕ) := ι → Fin (M + 1)

/-- The total photon number `|n|` of a truncated label. -/
def boxTotal {ι : Type} [Fintype ι] {M : ℕ} (n : Box ι M) : ℕ := ∑ j, (n j : ℕ)

/-- A matrix on `span{|n⟩ : n ∈ {0..M}^ι}` as an operator on `ℓ²(ℕ^ι)` (zero off the box). -/
def boxEmbed {ι : Type} [Fintype ι] {M : ℕ} (X : Matrix (Box ι M) (Box ι M) ℂ) : Op ι :=
  fun n n' => if h : InBox M n ∧ InBox M n' then
    X (fun j => ⟨n j, Nat.lt_succ_of_le (h.1 j)⟩) (fun j => ⟨n' j, Nat.lt_succ_of_le (h.2 j)⟩)
  else 0

/-- The empirical average `(1/N) Σ_{i=1}^N X(ω_i)` of `N` rounds (81). -/
def empAvg {Ω κ : Type} {N : ℕ} (X : Ω → Matrix κ κ ℂ) (ω : Fin N → Ω) : Matrix κ κ ℂ :=
  ((N : ℂ)⁻¹) • ∑ i, X (ω i)

/-- Operator norm `‖K‖_∞` of a finite real matrix (Euclidean operator norm). -/
def matOpNorm {κ : Type} [Fintype κ] [DecidableEq κ] (K : Matrix κ κ ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℝ) K‖

/-! ## Local homodyne detection (Section V-A) -/

/-- Generalized Laguerre polynomial (33): `L_k^{(j)}(x) = Σ_{l=0}^k (k+j)!/((k−l)!(j+l)!) (−x)^l/l!`. -/
def laguerre (k j : ℕ) (x : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (k + 1), (Nat.factorial (k + j) : ℝ) /
    ((Nat.factorial (k - l) : ℝ) * (Nat.factorial (j + l) : ℝ)) * (-x) ^ l / (Nat.factorial l : ℝ)

/-- The single-mode characteristic function `χ_{|k⟩⟨j|}(w) = Tr[|k⟩⟨j| D(w)]`, `w ∈ ℝ²` (28). -/
def charDyad1 (k j : ℕ) (w : ℝ × ℝ) : ℂ :=
  charFn (ι := Unit) (dyad (fun _ => k) (fun _ => j))
    (fun i => match i with | Sum.inl _ => w.1 | Sum.inr _ => w.2)

/-- The matrix entries of the homodyne constant `Σ_r^{(α)}(M)` (85), indexed by
`n₁, n₂ ∈ {0..M}^r`, with `m_j = min{n₁(j), n₂(j)}`, `M_j = max{n₁(j), n₂(j)}`:
`((1+|n₁|)(1+|n₂|))^{α/2} Π_{j=1}^r √(n₂(j)!/n₁(j)!) ∫ dy |√π y|^{1+M_j−m_j} e^{−|y|²/(8π)}
|L_{M_j}^{(M_j−m_j)}(π|y|²)|`, the integral over `y ∈ ℝ`. -/
def sigmaHomMatrix (α : ℝ) (r M : ℕ) : Matrix (Box (Fin r) M) (Box (Fin r) M) ℝ :=
  fun n₁ n₂ =>
    (((1 : ℝ) + boxTotal n₁) * ((1 : ℝ) + boxTotal n₂)) ^ (α / 2) *
      ∏ j, (Real.sqrt ((Nat.factorial (n₂ j : ℕ) : ℝ) / (Nat.factorial (n₁ j : ℕ) : ℝ)) *
        ∫ y : ℝ, |Real.sqrt Real.pi * y| ^ (1 + (max (n₁ j : ℕ) (n₂ j) - min (n₁ j : ℕ) (n₂ j))) *
          Real.exp (-(|y| ^ 2) / (8 * Real.pi)) *
          |laguerre (max (n₁ j : ℕ) (n₂ j)) (max (n₁ j : ℕ) (n₂ j) - min (n₁ j : ℕ) (n₂ j))
            (Real.pi * |y| ^ 2)|)

/-- `Σ_r^{(α)}(M)`: the operator norm of the `(M+1)^r × (M+1)^r` matrix (85). -/
def sigmaHom (α : ℝ) (r M : ℕ) : ℝ := matOpNorm (sigmaHomMatrix α r M)

/-- The law of the rotation angles: `θ_j` independent and uniform on `[−π, π]` (Haar measure of
`Sp(2) ∩ SO(2) ≃ U(1)`), p. 12. -/
def angleLaw (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ => (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Icc (-Real.pi) Real.pi))

instance (m : ℕ) : IsProbabilityMeasure (angleLaw m) := by
  unfold angleLaw
  refine @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ (fun _ => ⟨?_⟩)
  rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
  have h : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
  exact ENNReal.inv_mul_cancel (by simpa using h) ENNReal.ofReal_ne_top

/-- The phase-space point `Σ_j t_j S_j(1, 0)^⊺ = Σ_j t_j (cos θ_j, sin θ_j)` (mode-wise). -/
def quadPoint {m : ℕ} (θ t : Fin m → ℝ) : Phase (Fin m) :=
  fun k => match k with
    | Sum.inl j => t j * Real.cos (θ j)
    | Sum.inr j => t j * Real.sin (θ j)

/-- `κ` is the outcome law of the local homodyne measurement of `ρ` at the angles `θ`: for each
`θ`, `κ θ` is the joint law on `ℝ^m` of the commuting quadratures `Q_j` with
`e^{−i y Q_j} = D(−y S_j(1,0)^⊺)`, i.e. its characteristic function is
`E[e^{i Σ_j t_j q_j}] = χ_ρ(Σ_j t_j S_j(1,0)^⊺)` (Lévy: this determines `κ θ`; the theorems
also require `κ` to be a Markov kernel, so that every `κ θ` is a probability measure). The quadrature
read off by mode `j` is the one paired in (84) with `χ_{|n₂⟩⟨n₁|}(S_j(y,0)^⊺)`. -/
def IsHomodyneKernel {m : ℕ} (ρ : Op (Fin m)) (κ : Kernel (Fin m → ℝ) (Fin m → ℝ)) : Prop :=
  ∀ θ t : Fin m → ℝ,
    ∫ q, Complex.exp (Complex.I * ((∑ j, t j * q j : ℝ) : ℂ)) ∂(κ θ) = charFn ρ (quadPoint θ t)

/-- The law of one homodyne round `(θ, q)`: uniform angles, then the quadrature outcomes. -/
def homodyneLaw {m : ℕ} (κ : Kernel (Fin m → ℝ) (Fin m → ℝ)) : Measure ((Fin m → ℝ) × (Fin m → ℝ)) :=
  angleLaw m ⊗ₘ κ

/-- The single-mode homodyne estimator entry (84), with the printed integral over `y ∈ ℝ`, the
corrected normalisation `½` (see the theorem items: the distributional limit on p. 14 has `π‖u‖`
in place of the printed `2π‖u‖`) and the phase `e^{−i(y,0)S_j^{−⊺}ΩS_j x_j} = e^{−i y q_j}`:
`ρ̂_j(M)_{n₁,n₂} = ½ ∫_ℝ dy |y| e^{−i y q_j} χ_{|n₂⟩⟨n₁|}(S_j(y,0)^⊺)`. -/
def homEntry (θj qj : ℝ) (n₁ n₂ : ℕ) : ℂ :=
  (1 / 2 : ℂ) * ∫ y : ℝ, ((|y| : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((y * qj : ℝ) : ℂ))) *
    charDyad1 n₂ n₁ (y * Real.cos θj, y * Real.sin θj)

/-- The homodyne estimator `ρ̂_A(M) = ⊗_{j∈A} (Σ_{n₁,n₂=0}^M ρ̂_j(M)_{n₁,n₂} |n₁⟩⟨n₂|)` (84) of the
round `(θ, q)`, as a matrix on `{0..M}^A`. -/
def homEst {m : ℕ} (M : ℕ) (A : Finset (Fin m)) (ω : (Fin m → ℝ) × (Fin m → ℝ)) :
    Matrix (Box A M) (Box A M) ℂ :=
  fun n₁ n₂ => ∏ j : A, homEntry (ω.1 j.1) (ω.2 j.1) (n₁ j) (n₂ j)

/-- `σ_A^{(N)}(M) = (1/N) Σ_i ρ̂_A^{(i)}(M)` for the homodyne rounds `ω`, as an operator on the
modes of `A`. -/
def homSigma {m N : ℕ} (M : ℕ) (A : Finset (Fin m))
    (ω : Fin N → (Fin m → ℝ) × (Fin m → ℝ)) : Op A :=
  boxEmbed (empAvg (homEst M A) ω)

/-- The truncation number (87): `M = ⌈(4E_r^{(n)}/ε)^{2/(n−α)}⌉`. -/
def mHom (E ε n α : ℝ) : ℕ := Nat.ceil ((4 * E / ε) ^ (2 / (n - α)))

/-- The right-hand side of (86) (with `log(2[m(M+1)]^r/δ)`) and of (89) (with `log(2L(M+1)^r/δ)`):
`((M+1)^{2r}/(3ε²)) {24Σ² + 4(Σ + E_r^{(α)})ε} × log(c/δ)`. -/
def sampleBound (M r : ℕ) (ε Sg Eα c δ : ℝ) : ℝ :=
  ((M + 1 : ℝ) ^ (2 * r) / (3 * ε ^ 2)) * (24 * Sg ^ 2 + 4 * (Sg + Eα) * ε) * Real.log (c / δ)

/-- The observable term `Tr[O X]` for `O = H^{α/2} B H^{α/2}`, read as `Tr[B (H^{α/2} X H^{α/2})]`
(`B = H^{−α/2} O H^{−α/2}` bounded). -/
def obsPair {ι : Type} [Fintype ι] (α : ℝ) (B X : Op ι) : ℂ := opTrace (opMul B (sandwich (α / 2) X))

/-! ## Local heterodyne detection (Section V-B) -/

/-- The heterodyne outcome law on `ℝ^{2m}`: density `⟨x|ρ|x⟩/(2π)^m` with respect to Lebesgue
measure, i.e. the POVM `{|x⟩⟨x| d^{2m}x/(2π)^m}` (normalisation of (24), (43)). -/
def hetLaw {m : ℕ} (ρ : Op (Fin m)) : Measure (Phase (Fin m)) :=
  volume.withDensity (fun x => ENNReal.ofReal (((2 * Real.pi) ^ m)⁻¹ * (braKet (coherent x) ρ).re))

/-- The heterodyne estimate `ρ̂(Z̃_{n₂n₁})` of the outcome `x`, paired as in (67)/(69) with the
shadow `χ_{ρ̂_A}(u) = e^{¼‖u‖² − i u^⊺Ωx_A}` (98):
`ρ̂(Z̃_{n₂n₁}) = ∫_{ℝ^{2r}} χ̃_{n₂n₁}(u) (e^{¼‖u‖² − i u^⊺Ωx_A})^* d^{2r}u/(2π)^r`. -/
def hetEntry {m : ℕ} (ξ : ℝ × ℝ → ℝ) (A : Finset (Fin m)) (x : Phase (Fin m)) (n₁ n₂ : Occ A) : ℂ :=
  (((2 * Real.pi) ^ A.card : ℝ) : ℂ)⁻¹ *
    ∫ u : Phase A, chiTilde ξ n₂ n₁ u *
      star (Complex.exp ((sqNorm u / 4 : ℝ) - Complex.I * (symp u (restrictPhase A x) : ℂ)))

/-- The heterodyne estimator `ρ̂_A(M) = Σ_{n₁,n₂ ∈ {0..M}^{|A|}} ρ̂(Z̃_{n₂n₁}) |n₁⟩⟨n₂|`. -/
def hetEst {m : ℕ} (ξ : ℝ × ℝ → ℝ) (M : ℕ) (A : Finset (Fin m)) (x : Phase (Fin m)) :
    Matrix (Box A M) (Box A M) ℂ :=
  fun n₁ n₂ => hetEntry ξ A x (fun j => (n₁ j : ℕ)) (fun j => (n₂ j : ℕ))

/-- `σ_A^{(N)}(M)` for the heterodyne rounds `ω`, as an operator on the modes of `A`. -/
def hetSigma {m N : ℕ} (ξ : ℝ × ℝ → ℝ) (M : ℕ) (A : Finset (Fin m)) (ω : Fin N → Phase (Fin m)) :
    Op A :=
  boxEmbed (empAvg (hetEst ξ M A) ω)

/-- The matrix `K_r(M, R)` (p. 15):
`K_r(M,R)_{n₁,n₂} = ((1+|n₁|)(1+|n₂|))^{α/2} ∫_{|u| ≤ R} |χ̃_{n₂n₁}(u)| e^{¼‖u‖²} d^{2r}u/(2π)^r`,
`n₁, n₂ ∈ {0..M}^r`, `u ∈ ℝ^{2r}`, `|u|` the Euclidean norm. -/
def kMatrix (ξ : ℝ × ℝ → ℝ) (α : ℝ) (r M : ℕ) (R : ℝ) : Matrix (Box (Fin r) M) (Box (Fin r) M) ℝ :=
  fun n₁ n₂ =>
    (((1 : ℝ) + boxTotal n₁) * ((1 : ℝ) + boxTotal n₂)) ^ (α / 2) *
      (((2 * Real.pi) ^ r)⁻¹ * ∫ u in {u : Phase (Fin r) | Real.sqrt (sqNorm u) ≤ R},
        ‖chiTilde ξ (fun j => (n₂ j : ℕ)) (fun j => (n₁ j : ℕ)) u‖ * Real.exp (sqNorm u / 4))

/-- `Σ̃_r^{(α)}(M, R) = ‖K_r(M, R)‖_∞` (p. 15). -/
def sigmaHet (ξ : ℝ × ℝ → ℝ) (α : ℝ) (r M : ℕ) (R : ℝ) : ℝ := matOpNorm (kMatrix ξ α r M R)

/-- The admissible truncation numbers of (101):
`{M′ ∈ ℕ : η² > 2M′², 2(1+M′)^{(α−n)/2} E_r^{(n)} + δ₀(η, M′, α/2, r) ≤ ε/2}`. -/
def mHetSet (η α n E ε : ℝ) (r : ℕ) : Set ℕ :=
  {M' | 2 * (M' : ℝ) ^ 2 < η ^ 2 ∧
    2 * (1 + (M' : ℝ)) ^ ((α - n) / 2) * E + delta0 η M' (α / 2) r ≤ ε / 2}

/-- `M` of (101): the least admissible truncation number. -/
def mHet (η α n E ε : ℝ) (r : ℕ) : ℕ := sInf (mHetSet η α n E ε r)

/-- The right-hand side of (102) (with `c = 2[m(M+1)]^r`) and of (104) (with `c = 2L(M+1)^r`), at
the fixed `η`: `((M+1)^{2r}/(3ε²)) log(c/δ) [24Σ̃² + 4(Σ̃ + E_r^{(α)} + δ₀(η, M, α/2, r))ε]`. -/
def sampleBoundHet (M r : ℕ) (ε Sg Eα d0 c δ : ℝ) : ℝ :=
  ((M + 1 : ℝ) ^ (2 * r) / (3 * ε ^ 2)) * Real.log (c / δ) * (24 * Sg ^ 2 + 4 * (Sg + Eα + d0) * ε)

/-! ## Entropy estimation (Section VI) -/

/-- The von Neumann entropy `S(X) = −Tr X ln X` in nats, `[0, ∞]`-valued (published
`extendedEntropyNats`, through finite compressions). -/
def entropy {ι : Type} (X : Op ι) : ℝ≥0∞ := extendedEntropyNats X

/-- The matrix polynomial `H^{(d)}(σ) = −Tr(σ − P_M) + Σ_{k=2}^d Tr[(P_M − σ)^k]/(k(k−1))`
(p. 17) on the truncated space, where `P_M` is the identity of `span{|n⟩ : n ∈ {0..M}^A}`. -/
def hPoly {κ : Type} [Fintype κ] [DecidableEq κ] (d : ℕ) (σ : Matrix κ κ ℂ) : ℂ :=
  -(σ - 1).trace + ∑ k ∈ Finset.Icc 2 d, ((1 - σ) ^ k).trace / ((k : ℂ) * ((k : ℂ) - 1))

/-- `ε′ = (ε²/(12(M+1)^r e)) 2^{−4(M+1)^r/ε}` (Theorem 12). -/
def epsPrime (ε : ℝ) (M r : ℕ) : ℝ :=
  ε ^ 2 / (12 * (M + 1 : ℝ) ^ r * Real.exp 1) * (2 : ℝ) ^ (-(4 * (M + 1 : ℝ) ^ r / ε))

end CVShadowTomo


