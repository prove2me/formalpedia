-- Prove2me | Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders
-- name    : ShadowIncapacity_Orders
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:13.193356+00:00
-- url     : https://prove2.me/theorems/01537dcf-f7da-58ba-8821-51aaff1cad50
-- title:
--   Complete less-noisy and BKM orders, complete observable shadowing, the outer defect, antidegradability and one-copy distillability
-- statement:
--   Channels $M:A\to E$ and $N:A\to B$ share the input; $R$ ranges over every finite reference.
--   1. **Complete less-noisy order** (S10)–(S11): $M\succeq_{cRE}N$ iff for every $R$ and all states $\rho_{RA},\sigma_{RA}$ with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, $D(M_R(\rho)\|M_R(\sigma))\ge D(N_R(\rho)\|N_R(\sigma))$.
--   2. **BKM metric** (S19) in the natural-log convention, evaluated in an eigenbasis $\sigma=\sum_i\lambda_i|i\rangle\langle i|$ (Eqs. (S44)–(S45)): $g_\sigma(X)=\sum_{i,j}\tilde X_{ij}\tilde X_{ji}\,\frac{\ln\lambda_i-\ln\lambda_j}{\lambda_i-\lambda_j}$ (read as $1/\lambda_i$ when $\lambda_i=\lambda_j$), $\tilde X=U^\dagger XU$. **Complete BKM order** (S20): $M\succeq_{cBKM}N$ iff for every $R$, faithful $\rho_{RA}$ and traceless Hermitian $X_{RA}$, $g_{M_R(\rho)}(M_R(X))\ge g_{N_R(\rho)}(N_R(X))$.
--   3. $\operatorname{Var}_\theta(Y)=\operatorname{Tr}(\theta Y^2)-\operatorname{Tr}(\theta Y)^2$ (S24).
--   4. **Shadow map** and **complete observable shadowing** (Definition S3): $J:L(H_B)\to L(H_E)$ complex-linear and adjoint preserving with $J^\dagger\circ M=N$ (S26) and, for every $R$, state $\rho_{RA}$ and Hermitian $Y_{RB}$, $\operatorname{Var}_{M_R(\rho)}(J_R(Y))\le\operatorname{Var}_{N_R(\rho)}(Y)$ (S27). $M$ completely shadows $N$ if a shadow map exists. $J$ is not assumed positive.
--   5. **Outer defect** (S29)–(S30): $\Delta_J(\tau)(Y)=N(\tau)Y-J^\dagger(M(\tau)J(Y))$, a superoperator on $K_B=L(H_B)$, written as a matrix in the basis $E_{jk}\leftrightarrow|j\rangle|k\rangle$: $[\Delta_J(\tau)]_{(j,k),(p,q)}=(\Delta_J(\tau)(E_{pq}))_{jk}$.
--   6. **Antidegradable** (p. 1): $N=D\circ N^c$ for a channel $D:E\to B$, where $N^c=\operatorname{Tr}_B V\cdot V^\dagger$ for an isometric extension $V$ of $N$, with a finite environment $\mathbb C^k$.
--   7. **One-copy distillable** (p. S18): there are local rank-two projections $P_A=W_AW_A^\dagger$, $P_B=W_BW_B^\dagger$ ($W$ isometries from $\mathbb C^2$) such that the post-selected two-qubit operator $(W_A\otimes W_B)^\dagger\rho(W_A\otimes W_B)$ is nonzero and not separable.
--
--   **Formalization Note** The resolvent integral (S19) is evaluated in closed form, $\int_0^\infty\frac{ds}{(\lambda_i+s)(\lambda_j+s)}=\frac{\ln\lambda_i-\ln\lambda_j}{\lambda_i-\lambda_j}$, as in (S44)–(S45). It is used only at faithful states: every statement using $\succeq_{cBKM}$ carries $M(1_A)\succ0$ and $N(1_A)\succ0$, as the paper's definition requires. The reference is `Fin r` for every $r$. Antidegradability quantifies over all isometric extensions; whether $D$ exists does not depend on the extension.
-- source:
--   arXiv:2607.24693v3, Eqs. (S10)–(S11), p. S3; Eqs. (S18)–(S20), p. S5; Eqs. (S44)–(S45), p. S10; Definition S3 and Eq. (S24), p. S6; Eqs. (S28)–(S30), p. S7; Section 1, p. 1; Section S4.1, p. S18

import Mathlib
import Definitions.hex_3e.hex_f3.Def_ShadowIncapacity_Entropy

/-!
# Complete less-noisy and BKM orders, complete observable shadowing, the outer defect,
# antidegradability and one-copy distillability

Zhu and Wang, arXiv:2607.24693v3: Eqs. (S10)–(S11) (p. S3, PDF 12); Eqs. (S18)–(S20) and
(S44)–(S45) (pp. S5, S10, PDF 14, 19); Definition S3 and Eq. (S24) (p. S6, PDF 15);
Eqs. (S28)–(S30) (p. S7, PDF 16); Section 1 (p. 1) and (S1) (p. S1); Section S4.1 (p. S18, PDF 27).

Channels `M_{A→E}` and `N_{A→B}` share the input `A`; the reference `R = Fin r` ranges over every
finite dimension `r`.
-/

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators

noncomputable section

variable {A B E : Type}

/-- The complete less-noisy order `M ⪰_cRE N`, Eqs. (S10)–(S11): for every finite reference `R`
and all states `ρ_{RA}, σ_{RA}` with `supp ρ ⊆ supp σ`,
`D(M_R(ρ) ‖ M_R(σ)) ≥ D(N_R(ρ) ‖ N_R(σ))` (base-2 relative entropy, `+∞` off support). -/
def CRE [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (M : SOp A E) (N : SOp A B) : Prop :=
  ∀ (r : ℕ) (ρ σ : Op (Fin r × A)), IsDensity ρ → IsDensity σ → SuppLE ρ σ →
    relEnt (ampR N ρ) (ampR N σ) ≤ relEnt (ampR M ρ) (ampR M σ)

/-- The reciprocal of the logarithmic mean, Eq. (S44):
`∫₀¹ dt / ((1 − t)x + t y) = (ln x − ln y)/(x − y)`, read as `1/x` when `x = y`. -/
def invLogMean (x y : ℝ) : ℝ :=
  if x = y then 1 / x else (Real.log x - Real.log y) / (x - y)

/-- The BKM metric `g_σ(X)` in the natural-log convention, Eq. (S19):
`g_σ(X) = ∫₀^∞ Tr[X(σ + s1)^{-1} X(σ + s1)^{-1}] ds`, evaluated in an eigenbasis
`σ = Σ_i λ_i |i⟩⟨i|` (Eqs. (S44)–(S45)): with `X̃ = U† X U`,
`g_σ(X) = Σ_{i,j} X̃_{ij} X̃_{ji} (ln λ_i − ln λ_j)/(λ_i − λ_j)` (the integral
`∫₀^∞ ds / ((λ_i + s)(λ_j + s))` in closed form). Used only for faithful `σ` (all `λ_i > 0`). -/
def bkm [Fintype B] [DecidableEq B] (σ X : Op B) : ℝ :=
  if h : σ.IsHermitian then
    let U : Op B := (h.eigenvectorUnitary : Op B)
    let Xt : Op B := star U * X * U
    ∑ i, ∑ j, invLogMean (h.eigenvalues i) (h.eigenvalues j) * (Xt i j * Xt j i).re
  else 0

/-- The complete BKM order `M ⪰_cBKM N`, Eq. (S20) (defined by the paper when `M(1_A) ≻ 0` and
`N(1_A) ≻ 0`; those hypotheses are carried by every statement that uses it): for every finite
reference `R`, every faithful state `ρ_{RA}` and every traceless Hermitian `X_{RA}`,
`g_{M_R(ρ)}(M_R(X)) ≥ g_{N_R(ρ)}(N_R(X))`. -/
def CBKM [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (M : SOp A E) (N : SOp A B) : Prop :=
  ∀ (r : ℕ) (ρ : Op (Fin r × A)), IsFaithfulState ρ →
    ∀ X : Op (Fin r × A), X.IsHermitian → X.trace = 0 →
      bkm (ampR N ρ) (ampR N X) ≤ bkm (ampR M ρ) (ampR M X)

/-- The variance `Var_θ(Y) = Tr(θY²) − Tr(θY)²`, Eq. (S24) (real parts; both traces are real for
a state `θ` and a Hermitian `Y`). -/
def variance [Fintype B] (θ Y : Op B) : ℝ :=
  (θ * (Y * Y)).trace.re - ((θ * Y).trace.re) ^ 2

/-- A shadow map, Definition S3: `J : L(H_B) → L(H_E)` is complex-linear and adjoint preserving,
`J† ∘ M = N` (Eq. (S26), Hilbert–Schmidt adjoint, on every operator), and for every finite
reference `R`, every state `ρ_{RA}` and every Hermitian `Y_{RB}`,
`Var_{M_R(ρ)}(J_R(Y)) ≤ Var_{N_R(ρ)}(Y)` (Eq. (S27)). `J` is not assumed positive. -/
def IsShadowMap [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
    [DecidableEq E] (M : SOp A E) (N : SOp A B) (J : SOp B E) : Prop :=
  IsCLinear J ∧ IsAdjPres J ∧ (∀ X : Op A, hsAdj J (M X) = N X) ∧
    ∀ (r : ℕ) (ρ : Op (Fin r × A)) (Y : Op (Fin r × B)), IsDensity ρ → Y.IsHermitian →
      variance (ampR M ρ) (ampR J Y) ≤ variance (ampR N ρ) Y

/-- Complete observable shadowing, Definition S3: `M` provides complete observable shadowing of
`N` if some shadow map exists. -/
def CompleteShadowing [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
    [DecidableEq E] (M : SOp A E) (N : SOp A B) : Prop :=
  ∃ J : SOp B E, IsShadowMap M N J

/-- The outer defect `Δ_J : L(H_A) → L(K_B)`, Eqs. (S29)–(S30):
`Δ_J(τ)(Y) = N(τ)Y − J†(M(τ)J(Y))`. The superoperator `Δ_J(τ)` on the Hilbert–Schmidt space
`K_B = L(H_B)` is represented by its matrix in the basis `E_{jk} ↔ |j⟩|k⟩` of `K_B`:
`[Δ_J(τ)]_{(j,k),(p,q)} = (Δ_J(τ)(E_{pq}))_{jk}`. -/
def outerDefect [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
    (N : SOp A B) (M : SOp A E) (J : SOp B E) : SOp A (B × B) :=
  fun τ => Matrix.of fun x y =>
    ((N τ * Matrix.single y.1 y.2 1 - hsAdj J (M τ * J (Matrix.single y.1 y.2 1)) : Op B)) x.1 x.2

/-- Antidegradability (Section 1, p. 1; complements as in (S1)): there are an isometric extension
`V : H_A → H_B ⊗ H_E` of `N` (`N = Tr_E V · V†`), with a finite environment `E = Fin k`, and a
channel `D : L(H_E) → L(H_B)` with `N = D ∘ N^c`, `N^c = Tr_B V · V†`. (Whether such a `D` exists
does not depend on the extension; quantifying over all of them is the standard notion.) -/
def IsAntidegradable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (N : SOp A B) :
    Prop :=
  ∃ (k : ℕ) (V : Matrix (B × Fin k) A ℂ), Vᴴ * V = 1 ∧
    (∀ X : Op A, BenyOreshkov.AQEC.stinespringMap V X = N X) ∧
    ∃ D : SOp (Fin k) B, IsChannel D ∧
      ∀ X : Op A, D (BenyOreshkov.AQEC.stinespringComp V X) = N X

/-- One-copy distillability (Section S4.1, p. S18): local rank-two projections `P_A = W_A W_A†`,
`P_B = W_B W_B†` on one copy produce, with nonzero probability, an entangled two-qubit state:
`σ = (W_A ⊗ W_B)† ρ (W_A ⊗ W_B) ≠ 0` (the unnormalized post-selected state on `C² ⊗ C²`, the
ranges of `P_A`, `P_B` identified with qubits through the isometries `W_A`, `W_B`) is not
separable. -/
def OneCopyDistillable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Op (A × B)) : Prop :=
  ∃ (WA : Matrix A (Fin 2) ℂ) (WB : Matrix B (Fin 2) ℂ), WAᴴ * WA = 1 ∧ WBᴴ * WB = 1 ∧
    (WA ⊗ₖ WB)ᴴ * ρ * (WA ⊗ₖ WB) ≠ 0 ∧ ¬ IsSeparable ((WA ⊗ₖ WB)ᴴ * ρ * (WA ⊗ₖ WB))

end

end ShadowIncapacity


