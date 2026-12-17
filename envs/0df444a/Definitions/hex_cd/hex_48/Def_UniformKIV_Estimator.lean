-- Prove2me | Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
-- name    : UniformKIV_Estimator
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:08:54.919093+00:00
-- url     : https://prove2.me/theorems/cd485fa8-da5f-5ef8-b5fa-9dabbca43445
-- title:
--   The KIV estimator, Algorithms 1–2, the bootstrap and confidence sets
-- statement:
--   For a sample $D=(Z_i,X_i,Y_i)_{i\le n}$:
--
--   1. **Empirical operators and estimator**: $\hat S_z$, $\hat S$, $\hat S^*$, $\hat T_\mu$, and $\hat h=(\hat T_\mu+\lambda)^{-1}\hat S^*(\hat S_z+\mu)^{-1}E_n[Y\phi(Z)]$, the minimizer of the empirical objective $\|(\hat S_z+\mu)^{-1/2}E_n\{(Y-h(X))\phi(Z)\}\|^2+\lambda\|h\|^2$.
--   2. **Algorithm 1**: kernel matrices $K_{XX}$, $K_{ZZ}$, $K_{xX}$ and $\hat h(x)=K_{xX}\{K K_{XX}+n\lambda\}^{-1}KY$, $K=K_{ZZ}(K_{ZZ}+n\mu)^{-1}$.
--   3. **Bootstrap** (Algorithm 2, p. 15): residuals $\hat\varepsilon$, $\hat V_i$, $B=\frac1n\sum_{i,j}(\hat V_i-\hat V_j)h_{ij}/\sqrt2$ with multipliers $h_{ij}$; the infeasible $Z_B$ with population $V_i$; Proposition A.1's matrices $D$, $c$.
--   4. **Inference**: $\hat t_\chi$ the upper $\chi$-quantile of the conditional law of $\|B\|$; the set $\hat C_{1-\chi}=\{\hat h+\hat t_\chi n^{-1/2}h:\|h\|\le1+1/\log n\}$; the band $[\hat h(x)\pm\hat t_\chi n^{-1/2}\kappa_x\{1+1/\log n\}]$; Definition 1 ($\tau$-valid: $P(h_0\in\hat C)\ge1-\chi-\tau$) and Definition 2 ($(\delta,\tau)$-sharp: $P\{h_0\in(1-\delta)\hat C+\delta\hat h\}\le1-\chi+\tau$).
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Algorithms 1–2, Definitions 1–2, Section 3.1, pp. 7–15

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model

open scoped InnerProductSpace Matrix
open MeasureTheory

namespace UniformKIV

/-!
# The KIV estimator, the anti-symmetric bootstrap and the confidence set and band (Algorithms 1–2)

Lob, Singh and Vijaykumar, *Uniform inference for kernel instrumental variable regression*,
arXiv:2511.21603v3: Algorithm 1 (p. 7, PDF 7), Definitions 1–2 (p. 9, PDF 9), Algorithm 2 and the
bootstrap `B` (pp. 14–15, PDF 14–15), the closed forms of Appendix A (pp. 27–31, PDF 27–31), the
summands `V_i`, `V̂_i` and the infeasible bootstrap `Z_B` (p. 70, PDF 70; p. 20), and the quantile
`t̂_χ` of Theorem 1 (p. 16, PDF 16).

**Formalization Note.**
* A sample is `D : Fin n → 𝒵 × 𝒳 × ℝ`, `D i = (Z_i, X_i, Y_i)`; `sampleLaw M n` is the law of an
  i.i.d. sample of size `n` from `M.P`. The bootstrap multipliers `hm : Fin n → Fin n → ℝ` have
  law `multLaw n` (i.i.d. `N(0,1)`), independent of the data.
* Empirical operators are sample averages `(1/n) Σ_i` of outer products; inverses are
  `Ring.inverse` (invertible for `µ, λ > 0`). `hHat` is the operator form
  `T̂_{µ,λ}^{-1} Ŝ*(Ŝ_z+µ)^{-1} E_n[Y ϕ(Z)]` of the estimator; Lemma A.2 identifies it with the
  minimizer of the empirical objective `empObj` (the sample version of (3)) and with Algorithm 1's
  closed form `alg1`. Matrix inverses are Mathlib's `Matrix.inv` (the inverse of an invertible
  matrix; `K_ZZ + nµI` and `K K_XX + nλI` are invertible for `µ, λ > 0`).
* `Vhat` and `Vpop` are the printed `V̂_i`, `V_i` (p. 70), with `ε̂_i = Y_i - ĥ(X_i)`,
  `S_i* = ψ(X_i) ⊗ ϕ(Z_i)*` and `E_n[ε̂ ϕ(Z)] = (1/n) Σ_i ε̂_i ϕ(Z_i)`.
  `bootB = (1/n) Σ_i Σ_j (V̂_i - V̂_j) h_ij / √2` is `B` (p. 15), `ZB` the same with `V_i` (p. 20).
* `tHat` is Theorem 1's `t̂_χ`: the upper `χ`-quantile of the conditional law of `‖B‖` given the
  data, i.e. of the image of `multLaw n` under `hm ↦ ‖B(D, hm)‖` (the multipliers are independent
  of the data, so this image is the conditional law); see `upperQuantile`. It is the exact
  conditional quantile, not Algorithm 2's Monte-Carlo approximation.
* `confSet` is Algorithm 2's `Ĉ_{1-χ} = {ĥ ± t̂_χ n^{-1/2} h : ‖h‖ ≤ 1 + 1/log n}`; `±` over a
  symmetric ball is a single `+`. `contractSet C δ c = (1-δ)C + δc` (Definition 2). The band is
  `[ĥ(x) ± t̂_χ n^{-1/2} κx {1 + 1/log n}]` (step 8). `IsValidSet` and `IsSharpSet` are
  Definitions 1 and 2 for a random set `C : Ω → Set H` under a law `Pn` (probabilities via
  `toReal` of a probability measure).
-/

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
  [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
  [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]

/-- The law of an i.i.d. sample of size `n` from `M.P`. -/
noncomputable def sampleLaw (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) : Measure (Fin n → 𝒵 × 𝒳 × ℝ) :=
  Measure.pi (fun _ : Fin n => M.P)

/-- `Ŝ_z = (1/n) Σ_i ϕ(Z_i) ⊗ ϕ(Z_i)*`. -/
noncomputable def SzHat (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) :
    Hz →L[ℝ] Hz :=
  (n : ℝ)⁻¹ • ∑ i, Szi M (D i)

/-- `Ŝ = (1/n) Σ_i ϕ(Z_i) ⊗ ψ(X_i)*`. -/
noncomputable def SHat (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) :
    Hx →L[ℝ] Hz :=
  (n : ℝ)⁻¹ • ∑ i, Si M (D i)

/-- `Ŝ*`. -/
noncomputable def SHatStar (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) :
    Hz →L[ℝ] Hx :=
  ContinuousLinearMap.adjoint (SHat M n D)

/-- `(Ŝ_z + µ)^{-1}`. -/
noncomputable def RzHat (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ : ℝ) :
    Hz →L[ℝ] Hz :=
  Ring.inverse (SzHat M n D + μ • (1 : Hz →L[ℝ] Hz))

/-- `T̂_µ = Ŝ*(Ŝ_z + µ)^{-1} Ŝ`. -/
noncomputable def TmuHat (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ : ℝ) :
    Hx →L[ℝ] Hx :=
  SHatStar M n D ∘L RzHat M n D μ ∘L SHat M n D

/-- `T̂_{µ,λ}^{-1} = (T̂_µ + λ)^{-1}`. -/
noncomputable def TmlHatInv (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam : ℝ) : Hx →L[ℝ] Hx :=
  Ring.inverse (TmuHat M n D μ + lam • (1 : Hx →L[ℝ] Hx))

/-- `E_n[Y ϕ(Z)] = (1/n) Σ_i Y_i ϕ(Z_i)`. -/
noncomputable def EnYphi (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) : Hz :=
  (n : ℝ)⁻¹ • ∑ i, (D i).2.2 • M.ϕ (D i).1

/-- The KIV estimator `ĥ = T̂_{µ,λ}^{-1} Ŝ*(Ŝ_z+µ)^{-1} E_n[Y ϕ(Z)]` (operator form). -/
noncomputable def hHat (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam : ℝ) : Hx :=
  TmlHatInv M n D μ lam (SHatStar M n D (RzHat M n D μ (EnYphi M n D)))

/-- The empirical regression objective (proof of Lemma A.2, p. 28):
`‖(Ŝ_z+µ)^{-1/2} E_n{(Y - h(X)) ϕ(Z)}‖² + λ‖h‖²`. -/
noncomputable def empObj (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam : ℝ) (h : Hx) : ℝ :=
  ⟪(n : ℝ)⁻¹ • ∑ i, ((D i).2.2 - ⟪h, M.ψ (D i).2.1⟫_ℝ) • M.ϕ (D i).1,
      RzHat M n D μ ((n : ℝ)⁻¹ • ∑ i, ((D i).2.2 - ⟪h, M.ψ (D i).2.1⟫_ℝ) • M.ϕ (D i).1)⟫_ℝ +
    lam * ‖h‖ ^ 2

/-- The Gram matrix `K_XX`, `(i,j)` entry `kx(X_i, X_j)`. -/
def KXX (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ⟪M.ψ (D i).2.1, M.ψ (D j).2.1⟫_ℝ

/-- The Gram matrix `K_ZZ`, `(i,j)` entry `kz(Z_i, Z_j)`. -/
def KZZ (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ⟪M.ϕ (D i).1, M.ϕ (D j).1⟫_ℝ

/-- The kernel vector `K_xX`, `i`-th entry `kx(x, X_i)`. -/
def KxX (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (x : 𝒳) : Fin n → ℝ :=
  fun i => ⟪M.ψ x, M.ψ (D i).2.1⟫_ℝ

/-- The outcome vector `Y`. -/
def Yvec {n : ℕ} (D : Fin n → 𝒵 × 𝒳 × ℝ) : Fin n → ℝ :=
  fun i => (D i).2.2

/-- `K = K_ZZ (K_ZZ + nµ I)^{-1}` (Algorithm 2, step 2). -/
noncomputable def Kmat (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  KZZ M n D * (KZZ M n D + ((n : ℝ) * μ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹

/-- Algorithm 1 (p. 7): `ĥ(x) = K_xX {K_ZZ(K_ZZ+nµI)^{-1} K_XX + nλI}^{-1} K_ZZ(K_ZZ+nµI)^{-1} Y`. -/
noncomputable def alg1 (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam : ℝ) (x : 𝒳) : ℝ :=
  KxX M n D x ⬝ᵥ
    ((KZZ M n D * (KZZ M n D + ((n : ℝ) * μ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * KXX M n D +
        ((n : ℝ) * lam) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
      ((KZZ M n D * (KZZ M n D + ((n : ℝ) * μ) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) *ᵥ Yvec D))

/-- The KIV residuals `ε̂_i = Y_i - ĥ(X_i)`. -/
noncomputable def residHat (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam : ℝ) (i : Fin n) : ℝ :=
  (D i).2.2 - ⟪hHat M n D μ lam, M.ψ (D i).2.1⟫_ℝ

/-- `E_n[ε̂ ϕ(Z)] = (1/n) Σ_i ε̂_i ϕ(Z_i)`. -/
noncomputable def EnResPhi (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam : ℝ) : Hz :=
  (n : ℝ)⁻¹ • ∑ i, residHat M n D μ lam i • M.ϕ (D i).1

/-- The feasible summand `V̂_i = T̂_{µ,λ}^{-1}{Ŝ*(Ŝ_z+µ)^{-1} ϕ(Z_i) ε̂_i + S_i*(Ŝ_z+µ)^{-1}
E_n[ε̂ϕ(Z)] - Ŝ*(Ŝ_z+µ)^{-1} S_{z,i} (Ŝ_z+µ)^{-1} E_n[ε̂ϕ(Z)]}` (p. 70). -/
noncomputable def Vhat (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam : ℝ) (i : Fin n) : Hx :=
  TmlHatInv M n D μ lam
    (SHatStar M n D (RzHat M n D μ (residHat M n D μ lam i • M.ϕ (D i).1)) +
      outer (M.ψ (D i).2.1) (M.ϕ (D i).1) (RzHat M n D μ (EnResPhi M n D μ lam)) -
      SHatStar M n D (RzHat M n D μ (Szi M (D i) (RzHat M n D μ (EnResPhi M n D μ lam)))))

/-- The infeasible summand `V_i = T_{µ,λ}^{-1}{S*(S_z+µ)^{-1} ϕ(Z_i)(Y_i - h_{µ,λ}(X_i))
+ S_i*(S_z+µ)^{-1} S(h0 - h_{µ,λ}) - S*(S_z+µ)^{-1} S_{z,i} (S_z+µ)^{-1} S(h0 - h_{µ,λ})}` (p. 70). -/
noncomputable def Vpop (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam : ℝ) (i : Fin n) : Hx :=
  TmlInv M μ lam
    (Sstar M (Rz M μ (((D i).2.2 - ⟪hml M μ lam, M.ψ (D i).2.1⟫_ℝ) • M.ϕ (D i).1)) +
      outer (M.ψ (D i).2.1) (M.ϕ (D i).1) (Rz M μ (S M (M.h0 - hml M μ lam))) -
      Sstar M (Rz M μ (Szi M (D i) (Rz M μ (S M (M.h0 - hml M μ lam))))))

/-- The bootstrap `B = (1/n) Σ_i Σ_j (V̂_i - V̂_j) h_ij / √2` (p. 15). -/
noncomputable def bootB (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam : ℝ) (hm : Fin n → Fin n → ℝ) : Hx :=
  (n : ℝ)⁻¹ • ∑ i, ∑ j, (hm i j / Real.sqrt 2) • (Vhat M n D μ lam i - Vhat M n D μ lam j)

/-- The infeasible bootstrap `Z_B = (1/n) Σ_i Σ_j (V_i - V_j) h_ij / √2` (pp. 20, 70). -/
noncomputable def ZB (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam : ℝ) (hm : Fin n → Fin n → ℝ) : Hx :=
  (n : ℝ)⁻¹ • ∑ i, ∑ j, (hm i j / Real.sqrt 2) • (Vpop M n D μ lam i - Vpop M n D μ lam j)

/-- `D = K diag(ε̂) + (I_n - K) diag(K ε̂)` (Algorithm 2, step 4; Proposition A.1). -/
noncomputable def Dmat (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Kmat M n D μ * Matrix.diagonal (residHat M n D μ lam) +
    (1 - Kmat M n D μ) * Matrix.diagonal (Kmat M n D μ *ᵥ residHat M n D μ lam)

/-- `c = (1/√2)(h - hᵀ) 1` (Proposition A.1). -/
noncomputable def cvec {n : ℕ} (hm : Fin n → Fin n → ℝ) : Fin n → ℝ :=
  (1 / Real.sqrt 2) • ((Matrix.of hm - (Matrix.of hm)ᵀ) *ᵥ (fun _ => (1 : ℝ)))

/-- Proposition A.1's closed form `K_xX (K K_XX + nλ I_n)^{-1} D c`. -/
noncomputable def propA1Form (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam : ℝ) (hm : Fin n → Fin n → ℝ) (x : 𝒳) : ℝ :=
  KxX M n D x ⬝ᵥ
    ((Kmat M n D μ * KXX M n D + ((n : ℝ) * lam) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
      (Dmat M n D μ lam *ᵥ cvec hm))

/-- Theorem 1's `t̂_χ`: `P(‖B‖ > t̂_χ | D) = χ`, the upper `χ`-quantile of the conditional law of
`‖B‖` given the data. -/
noncomputable def tHat (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam χ : ℝ) : ℝ :=
  upperQuantile ((multLaw n).map (fun hm => ‖bootB M n D μ lam hm‖)) χ

/-- Algorithm 2's `H_x` confidence set `Ĉ_{1-χ} = {ĥ ± t̂_χ n^{-1/2} h : ‖h‖ ≤ 1 + 1/log n}`. -/
noncomputable def confSet (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam χ : ℝ) : Set Hx :=
  {g | ∃ h : Hx, ‖h‖ ≤ 1 + 1 / Real.log n ∧
    g = hHat M n D μ lam + (tHat M n D μ lam χ / Real.sqrt n) • h}

/-- Algorithm 2's uniform band `Ĉ_{1-χ}(x) = [ĥ(x) ± t̂_χ n^{-1/2} κx {1 + 1/log n}]`. -/
noncomputable def confBand (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam χ κx : ℝ) (x : 𝒳) : Set ℝ :=
  Set.Icc
    (⟪hHat M n D μ lam, M.ψ x⟫_ℝ -
      tHat M n D μ lam χ / Real.sqrt n * κx * (1 + 1 / Real.log n))
    (⟪hHat M n D μ lam, M.ψ x⟫_ℝ +
      tHat M n D μ lam χ / Real.sqrt n * κx * (1 + 1 / Real.log n))

/-- The contracted set `(1-δ) C + δ c` of Definition 2. -/
def contractSet {E : Type*} [AddCommGroup E] [Module ℝ E] (C : Set E) (δ : ℝ) (c : E) : Set E :=
  {y | ∃ g ∈ C, y = (1 - δ) • g + δ • c}

/-- Definition 1 (p. 9): `C` is `τ`-valid at level `χ` for `h0`: `P(h0 ∈ C) ≥ 1 - χ - τ`. -/
def IsValidSet {Ω E : Type*} [MeasurableSpace Ω] (Pn : Measure Ω) (C : Ω → Set E) (h0 : E)
    (χ τ : ℝ) : Prop :=
  1 - χ - τ ≤ (Pn {ω | h0 ∈ C ω}).toReal

/-- Definition 2 (p. 9): `C` is `(δ, τ)`-sharp at level `χ`: `P{h0 ∈ (1-δ)C + δĥ} ≤ 1 - χ + τ`. -/
def IsSharpSet {Ω E : Type*} [MeasurableSpace Ω] [AddCommGroup E] [Module ℝ E]
    (Pn : Measure Ω) (C : Ω → Set E) (center : Ω → E) (h0 : E) (χ δ τ : ℝ) : Prop :=
  (Pn {ω | h0 ∈ contractSet (C ω) δ (center ω)}).toReal ≤ 1 - χ + τ

end UniformKIV


