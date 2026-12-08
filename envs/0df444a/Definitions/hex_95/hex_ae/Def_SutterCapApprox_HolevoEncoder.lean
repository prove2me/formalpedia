-- Prove2me | Definitions.hex_95.hex_ae.Def_SutterCapApprox_HolevoEncoder
-- name    : SutterCapApprox_HolevoEncoder
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:10.572418+00:00
-- url     : https://prove2.me/theorems/95aebf01-be76-576f-af45-767d9011a7df
-- title:
--   Holevo capacity $C_X(\Phi)$, universal encoder $E$ on the box $R$, $\gamma_M$, $f_\lambda$, $L_{N,M}$, gradient (37), estimators (47) and $Z_n$, Appendix G's $\bar S$, $T_n$, $T$, $K_{N,M}$
-- statement:
--   Section 4 (pp. 16-22) and Appendix G (pp. 31-33). $\Phi:M_N(\mathbb C)\to M_M(\mathbb C)$ is a linear CPTP map.
--
--   - **Holevo capacity** (41): $C_X(\Phi)=\sup_{\{p_i,\rho_i\}}H(\sum_ip_i\Phi(\rho_i))-\sum_ip_iH(\Phi(\rho_i))$ over finite ensembles of density matrices (bits).
--   - **Universal encoder** (Remark 4.1): $R=[0,\pi]^{N-2}\times[0,2\pi]\times[0,\pi]^{N-1}\ni(\theta_1,\dots,\theta_{N-1},\varphi_1,\dots,\varphi_{N-1})$, $|v\rangle=(\cos\theta_1,\sin\theta_1\cos\theta_2e^{i\varphi_1},\dots,\sin\theta_1\cdots\sin\theta_{N-2}\cos\theta_{N-1}e^{i\varphi_{N-2}},\sin\theta_1\cdots\sin\theta_{N-1}e^{i\varphi_{N-1}})^\top$, $E(r)=|v\rangle\langle v|$. $\ell^1$ norms $\sum_i|r_i|$ on $\mathbb R^{2N-2}$ and $\sum_j|z_j|$ on $\mathbb C^N$.
--   - $\gamma_M=\min_{\rho\in D(H_A)}\min\operatorname{spec}\Phi(\rho)$ (Assumption 4.2); $f_\lambda(x)=\operatorname{tr}[\Phi(E(x))\lambda]-H(\Phi(E(x)))$; $L_{N,M}=2N\sqrt N(M\log(\frac1{\gamma_M}\vee e)+\sqrt M\log(\frac1{\gamma_Me}\vee e))$ (Lemma 4.6).
--   - $\nabla G_\nu(\lambda)=\int_R2^{f_\lambda/\nu}\Phi(E(x))\,dx/\int_R2^{f_\lambda/\nu}\,dx$ (37); the uniform-sampling estimator $\nabla\tilde G_\nu(\lambda)=\sum_i2^{f_\lambda(X_i)/\nu}\Phi(E(X_i))/\sum_i2^{f_\lambda(X_i)/\nu}$ (47); $K_{N,M}=\frac1{576}2^{-4\sqrt NL_{N,M}/\nu}$.
--   - Appendix G: $g_\lambda=f_\lambda-\max_Rf_\lambda\le0$, $\bar S(\lambda)=\int_R2^{g_\lambda/\nu}dx$, $T_n(\lambda)=\frac1n\sum_i2^{g_\lambda(X_i)/\nu}(\rho_{X_i}-\rho_{x^\star})$ with $\rho_x=\Phi(E(x))$ and $x^\star$ a maximizer of $f_\lambda$; $T(\lambda)=\frac1{\mathrm{Leb}(R)}\int_R2^{g_\lambda/\nu}(\rho_x-\rho_{x^\star})dx=\mathbb E[T_n(\lambda)]$ for uniform samples (the printed $T$ omits $1/\mathrm{Leb}(R)$; Claim G.2 is corrected accordingly).
--   - Importance sampling: $Q(x)=2^{f_\lambda(x)/\nu}/\int_R2^{f_\lambda/\nu}$ on $R$, $Z_n=\frac1n\sum_i\Phi(E(X_i))$.
--
--   **Formalization Note** $\mathbb R^{2N-2}$ is $\mathbb R^{N-1}\times\mathbb R^{N-1}$ (first factor $\theta$, second $\varphi$), indices 0-based, with Lebesgue (product) measure. Gradients are for $\operatorname{Re}\operatorname{tr}A^\dagger B$, so the paper's transposes $\rho_x^\top$ in (37) and Appendix G do not appear; operator norms and the Loewner order are unchanged when both sides are transposed. $C_X$ is an $\mathrm{EReal}$ supremum; $\gamma_M$ a real infimum over density matrices (attained by compactness).
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Section 4, pp. 16-22, (37), (41), (47), Remark 4.1, Assumption 4.2; Appendix G, pp. 31-33

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous

set_option autoImplicit false

/-!
# Holevo capacity, the universal encoder and the gradient estimators (Section 4)

D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, *Efficient Approximation of Quantum
Channel Capacities*, arXiv:1407.8202v1, Section 4, pp. 16-22, (37), (41), (47), Remark 4.1,
Assumption 4.2, Lemma 4.6, and Appendix G, pp. 31-33.

* A quantum channel `Φ : B(H_A) → B(H_B)`, `N = dim H_A`, `M = dim H_B`, is a `ℂ`-linear map
  `Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ` that is completely positive and trace
  preserving (the published `WildeQIT.EntBreaking.IsQuantumChannel`).
* The parameter space `ℝ^{2N−2}` of the universal encoder is `ℝ^{N−1} × ℝ^{N−1}`, the first factor
  holding `(θ₁, …, θ_{N−1})` and the second `(φ₁, …, φ_{N−1})` (0-based in Lean); its Lebesgue
  measure is the product measure `volume`.
* Gradients are taken for the real inner product `Re tr A†B` on `H^M`, so `∇G_ν(λ)` is
  `∫ ρ_x p(x) dx`; the paper's entrywise derivatives in (37) and Appendix G produce the transposes
  `ρ_x^⊤`. Operator norms and the Loewner order are unchanged when both sides are transposed.
-/

noncomputable section

namespace SutterCapApprox

open Matrix MeasureTheory
open ShadowTomography.QuantumLB (vnEntropy)

/-- The Holevo capacity (41) (p. 16): `C_X(Φ) = sup_{p_i, ρ_i} H(∑ᵢ pᵢ Φ(ρᵢ)) − ∑ᵢ pᵢ H(Φ(ρᵢ))`
over finite ensembles of density matrices (bits), an `EReal` supremum. -/
def holevoCap {N M : ℕ} (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ) : EReal :=
  ⨆ (n : ℕ) (p : Fin n → ℝ) (ρ : Fin n → Matrix (Fin N) (Fin N) ℂ)
    (_ : (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧ ∀ k, SuperaddPerm.IsDensity (ρ k)),
    ((vnEntropy (∑ k, (p k : ℂ) • Φ (ρ k)) - ∑ k, p k * vnEntropy (Φ (ρ k)) : ℝ) : EReal)

/-- The parameter space `ℝ^{2N−2} = ℝ^{N−1} × ℝ^{N−1}` of the universal encoder (Remark 4.1):
`r = (θ, φ)`. -/
abbrev EncParam (N : ℕ) : Type := (Fin (N - 1) → ℝ) × (Fin (N - 1) → ℝ)

/-- The box `R = [0,π]^{N−2} × [0,2π] × [0,π]^{N−1}` of Remark 4.1 (p. 17):
`θ₁, …, θ_{N−2} ∈ [0, π]`, `θ_{N−1} ∈ [0, 2π]`, `φ₁, …, φ_{N−1} ∈ [0, π]`. -/
def encR (N : ℕ) : Set (EncParam N) :=
  {r | (∀ i : Fin (N - 1), 0 ≤ r.1 i ∧
      r.1 i ≤ (if (i : ℕ) + 2 = N then 2 * Real.pi else Real.pi)) ∧
    ∀ i : Fin (N - 1), 0 ≤ r.2 i ∧ r.2 i ≤ Real.pi}

/-- The `i`-th coordinate (0-based) of `f : ℝ^n`, `0` past the end. -/
def coordAt {n : ℕ} (f : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then f ⟨i, h⟩ else 0

/-- The unit vector `|r⟩ = v(r) ∈ ℂ^N` of Remark 4.1 (pp. 17-18):
`v = (cos θ₁, sin θ₁ cos θ₂ e^{iφ₁}, …, sin θ₁⋯sin θ_{N−2} cos θ_{N−1} e^{iφ_{N−2}},
sin θ₁⋯sin θ_{N−1} e^{iφ_{N−1}})`. With 0-based `j`: `v_j = (∏_{i<j} sin θ_i) ·
(cos θ_j if j < N−1, else 1) · (1 if j = 0, else e^{iφ_{j−1}})`. -/
def encV (N : ℕ) (r : EncParam N) : Fin N → ℂ :=
  fun j =>
    ((∏ i ∈ Finset.range j, Real.sin (coordAt r.1 i)) *
        (if (j : ℕ) + 1 < N then Real.cos (coordAt r.1 j) else 1) : ℝ) *
      (if (j : ℕ) = 0 then 1 else Complex.exp (Complex.I * (coordAt r.2 ((j : ℕ) - 1) : ℂ)))

/-- The universal encoder `E(r) = |r⟩⟨r|` (Remark 4.1, Fig. 1). -/
def encE (N : ℕ) (r : EncParam N) : Matrix (Fin N) (Fin N) ℂ :=
  fun a b => encV N r a * star (encV N r b)

/-- The `ℓ₁` norm on `ℝ^{2N−2}`: `∑ᵢ |θᵢ| + ∑ᵢ |φᵢ|`. -/
def l1P {N : ℕ} (r : EncParam N) : ℝ :=
  ∑ i, |r.1 i| + ∑ i, |r.2 i|

/-- The `ℓ₁` norm on `ℂ^n`: `∑ⱼ |zⱼ|`. -/
def l1C {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ∑ j, ‖z j‖

variable {N M : ℕ}

/-- Assumption 4.2 (p. 18): `γ_M := min_{ρ ∈ D(H_A)} min spec Φ(ρ)`. -/
def gammaM (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  sInf ((fun ρ => minEig (Φ ρ)) '' {ρ | SuperaddPerm.IsDensity ρ})

/-- `f_λ(x) = tr[Φ(E(x)) λ] − H(Φ(E(x)))` (Lemma 4.6, p. 19; Appendix G, p. 31). -/
def fLam (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (lam : Matrix (Fin M) (Fin M) ℂ) (x : EncParam N) : ℝ :=
  (Φ (encE N x) * lam).trace.re - vnEntropy (Φ (encE N x))

/-- `L_{N,M} = 2N√N (M log(1/γ_M ∨ e) + √M log(1/(γ_M e) ∨ e))` (Lemma 4.6, p. 19). -/
def lipNM (N M : ℕ) (γ : ℝ) : ℝ :=
  2 * N * Real.sqrt N * ((M : ℝ) * Real.logb 2 (max γ⁻¹ (Real.exp 1))
    + Real.sqrt M * Real.logb 2 (max (1 / (γ * Real.exp 1)) (Real.exp 1)))

/-- The weight `2^{f_λ(x)/ν}`. -/
def wLam (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ) (ν : ℝ)
    (lam : Matrix (Fin M) (Fin M) ℂ) (x : EncParam N) : ℝ :=
  (2 : ℝ) ^ (fLam Φ lam x / ν)

/-- The unconstrained gradient (37) (p. 15) for the cq channel `x ↦ Φ(E(x))` on `R`:
`∇G_ν(λ) = ∫_R 2^{f_λ(x)/ν} Φ(E(x)) dx / ∫_R 2^{f_λ(x)/ν} dx`. -/
def gradG4 (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ) (ν : ℝ)
    (lam : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (∫ x in encR N, wLam Φ ν lam x)⁻¹ • wstar (fun x => Φ (encE N x)) (encR N) (wLam Φ ν lam)

/-- The uniform-sampling estimator (47) (p. 20):
`∇̃G_ν(λ) = ∑ᵢ 2^{f_λ(Xᵢ)/ν} Φ(E(Xᵢ)) / ∑ᵢ 2^{f_λ(Xᵢ)/ν}` at the samples `X₁, …, X_n`. -/
def estUnif (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ) (ν : ℝ)
    (lam : Matrix (Fin M) (Fin M) ℂ) {n : ℕ} (xs : Fin n → EncParam N) :
    Matrix (Fin M) (Fin M) ℂ :=
  (∑ i, wLam Φ ν lam (xs i))⁻¹ • ∑ i, wLam Φ ν lam (xs i) • Φ (encE N (xs i))

/-- `K_{N,M} = (1/576) 2^{−4√N L_{N,M}/ν}` (Lemma 4.10, p. 21; Claim G.4, p. 33), as a function of
the Lipschitz constant `L`. -/
def KNM (N : ℕ) (L ν : ℝ) : ℝ :=
  (1 / 576) * (2 : ℝ) ^ (-(4 * Real.sqrt N * L / ν))

/-- `f̄_λ = max_{x ∈ R} f_λ(x)` (Appendix G, p. 31). -/
def fMax (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (lam : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  sSup (fLam Φ lam '' encR N)

/-- `g_λ(x) = f_λ(x) − f̄_λ ≤ 0` (Appendix G, p. 31). -/
def gLam (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (lam : Matrix (Fin M) (Fin M) ℂ) (x : EncParam N) : ℝ :=
  fLam Φ lam x - fMax Φ lam

/-- `S̄(λ) = ∫_R 2^{g_λ(x)/ν} dx` (Appendix G, p. 32). -/
def Sbar (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ) (ν : ℝ)
    (lam : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  ∫ x in encR N, (2 : ℝ) ^ (gLam Φ lam x / ν)

/-- The Appendix G sample mean (pp. 32-33) at a maximizer `x⋆` of `f_λ` on `R`:
`T_n(λ) = (1/n) ∑ᵢ 2^{g_λ(Xᵢ)/ν} (ρ_{Xᵢ} − ρ_{x⋆})`, `ρ_x = Φ(E(x))`; as a function of the samples
it is the function `f` of Claim G.1. -/
def Tn (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ) (ν : ℝ)
    (lam : Matrix (Fin M) (Fin M) ℂ) (xstar : EncParam N) {n : ℕ} (xs : Fin n → EncParam N) :
    Matrix (Fin M) (Fin M) ℂ :=
  (1 / (n : ℝ)) • ∑ i, (2 : ℝ) ^ (gLam Φ lam (xs i) / ν) •
    (Φ (encE N (xs i)) - Φ (encE N xstar))

/-- The mean of `T_n(λ)` for uniform samples on `R` (Claim G.2 as corrected):
`T(λ) = (1/Leb(R)) ∫_R 2^{g_λ(x)/ν} (ρ_x − ρ_{x⋆}) dx`. The printed `T(λ)` omits the factor
`1/Leb(R)`. -/
def Tmean (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ) (ν : ℝ)
    (lam : Matrix (Fin M) (Fin M) ℂ) (xstar : EncParam N) : Matrix (Fin M) (Fin M) ℂ :=
  ((volume (encR N)).toReal)⁻¹ •
    wstar (fun x => Φ (encE N x) - Φ (encE N xstar)) (encR N)
      (fun x => (2 : ℝ) ^ (gLam Φ lam x / ν))

/-- The importance-sampling density `Q(x) = 2^{f_λ(x)/ν} / ∫_R 2^{f_λ/ν}` on `R` (p. 22), `0` off
`R`. -/
def Qdens (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ) (ν : ℝ)
    (lam : Matrix (Fin M) (Fin M) ℂ) (x : EncParam N) : ℝ :=
  (encR N).indicator (fun y => wLam Φ ν lam y / ∫ z in encR N, wLam Φ ν lam z) x

/-- `Z_n = (1/n) ∑ᵢ Φ(E(Xᵢ))` (p. 22). -/
def Zn (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ) {n : ℕ}
    (xs : Fin n → EncParam N) : Matrix (Fin M) (Fin M) ℂ :=
  (1 / (n : ℝ)) • ∑ i, Φ (encE N (xs i))

end SutterCapApprox


