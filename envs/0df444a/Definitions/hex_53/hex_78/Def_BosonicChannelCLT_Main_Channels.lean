-- Prove2me | Definitions.hex_53.hex_78.Def_BosonicChannelCLT_Main_Channels
-- name    : BosonicChannelCLT_Main_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:09.903771+00:00
-- url     : https://prove2.me/theorems/53786c85-9071-5524-9c6d-ef1e861e2831
-- title:
--   Gaussian, linear, replacement, additive-noise and dephasing channels; the Gaussification matrices $X$, $Y$ of Eq. (13)
-- statement:
--   1. **Gaussian channel with parameters $(X,Y)$.** Here $X,Y$ are real $2\times2$ matrices. A channel $\mathcal G$ is the centered Gaussian channel with these parameters if, for every trace-class $T$ and $z\in\mathbb C$,
--   $$\chi_{\mathcal G(T)}(z)=\chi_T(z')\,\exp\!\big(-\tfrac14\,\xi(z)^\top Y\xi(z)\big),\qquad \xi(z')=X^\top\xi(z).$$
--   On Gaussian states this is the action $\gamma\mapsto X\gamma X^\top+Y$, $d\mapsto Xd$ of Eq. (5). No physicality condition is imposed.
--   2. **Linear channel (Eq. (8)).** A channel $\mathcal N$ with $\mathcal N^\dagger(D_z)=f(z)D_{L(z)}$, i.e. $\chi_{\mathcal N(T)}(z)=f(z)\chi_T(L(z))$, for a scaling function $f$ and a real-linear map $L:\mathbb C\to\mathbb C$.
--   3. **Gaussification data (Eq. (13)).** Let $E_1=|0\rangle\langle1|+|1\rangle\langle0|$ and $E_2=-i|0\rangle\langle1|+i|1\rangle\langle0|$. Then
--   $$X_{jk}=\tfrac1{\sqrt2}\operatorname{Tr}[R_j\,\mathcal N(E_k)],\qquad Y=V-XX^\top,$$
--   with $V=\gamma(\mathcal N(|0\rangle\langle0|))$. The **hypotheses of Theorem 1** are: $\mathcal N$ is a channel, $\mathcal N(|0\rangle\langle0|)$ is centered with $M_2<\infty$, and $\mathcal N(|1\rangle\langle0|)$ has a finite first-order moment.
--   4. **Examples.**
--      - The replacement channel $\mathcal N_\rho(T)=\operatorname{Tr}[T]\rho$.
--      - The additive-noise channel $\mathcal N_W(T)=\int D_\omega TD_\omega^\dagger\,d\mu_W(\omega)$ (Eq. (11)), with the law $\mu_W$ of $W^{\boxplus n}=(W_1+\cdots+W_n)/\sqrt n$, the symplectic characteristic function $\chi_W(z)=\mathbb E[e^{z\bar W-\bar zW}]$ and the covariance matrix of $(\operatorname{Re}W,\operatorname{Im}W)$. A law is a centered complex Gaussian with covariance $S$ if $\mathbb E[e^{i(t_0\operatorname{Re}W+t_1\operatorname{Im}W)}]=e^{-t^\top St/2}$.
--      - The dephasing channel $\mathcal N_p(T)=\int_0^{2\pi}e^{i\theta a^\dagger a}Te^{-i\theta a^\dagger a}p(\theta)\,d\theta$ for a probability density $p$ on $[0,2\pi]$, with $\Phi_p(k)=\int_0^{2\pi}e^{i\theta k}p(\theta)\,d\theta$, and the rotation matrices $R(\varphi)$.
--
--   **Formalization Note** The Gaussian-channel predicate deliberately omits the uncertainty relation $Y+i\Omega\ge iX\Omega X^\top$. That relation is Corollary 2, and bundling it here would make the corollary true by definition. The entries of $X$ are real parts of the traces; for a channel those traces are already real. $\mathcal N_W$ and $\mathcal N_p$ are written entrywise in the Fock basis as Bochner and interval integrals. The law of $W$ may be any probability measure on $\mathbb C$; the paper writes a density.
-- source:
--   H. Mehrabi, L. Lami, M. M. Wilde, Central Limit Theorem for Bosonic Quantum Channels, arXiv:2605.16782v1, p. 3 (Eq. (5), Gaussian channels; Eq. (8), linear channels), p. 4 (Eqs. (10)–(13)), p. 6 (dephasing channel)

import Mathlib
import Definitions.hex_6c.hex_3e.Def_BosonicChannelCLT_Main_Operators
import Definitions.hex_49.hex_fc.Def_BosonicChannelCLT_Main_Fock

/-!
# Gaussian, linear, replacement, additive-noise and dephasing channels; the Gaussification data

Mehrabi, Lami, Wilde, *Central Limit Theorem for Bosonic Quantum Channels*, arXiv:2605.16782v1:
p. 3 (Eq. (5), Gaussian channels; Eq. (8), linear channels), p. 4 (Eqs. (10)–(13)),
p. 6 (bosonic dephasing channel).

* `IsGaussianChannelWith X Y G`: `G` is a channel and, for every trace-class `T` and `z ∈ ℂ`,
  `χ_{G(T)}(z) = χ_T(z') · exp(−¼ ξ(z)ᵀ Y ξ(z))` with `ξ(z') = Xᵀ ξ(z)`. On Gaussian states this is
  exactly `γ ↦ XγXᵀ + Y`, `d ↦ Xd` (Eq. (5)). No physicality inequality is imposed.
* `IsLinearChannel N f L`: `N` is a channel with `N†(D_z) = f(z) D_{L(z)}` (Eq. (8)), i.e.
  `χ_{N(T)}(z) = f(z) χ_T(L(z))` for all trace-class `T`, with `L` real-linear.
* `gaussX N`, `gaussY N`: the matrices `X`, `Y` of Eq. (13).
* `CLTHypotheses N`: the hypotheses of Theorem 1.
* `replaceCh ρ`, `addNoise μ`, `noiseConv μ n` (law of `W^{⊞n}`), `noiseChar μ` (symplectic
  characteristic function of `W`), `lawCov μ`, `IsCenteredGaussianLaw`.
* `dephase p`, `dephChar p` (`Φ_p`), `IsPhaseDensity p`, `rot φ`.
-/

noncomputable section

open scoped ENNReal ComplexConjugate
open MeasureTheory

namespace BosonicChannelCLT.Main

attribute [local instance] Classical.propDecidable

/-- `G` is a **centered Gaussian channel with parameters `(X, Y)`** (`X` real `2 × 2`, `Y` real
`2 × 2`): a channel with `χ_{G(T)}(z) = χ_T(z') exp(−¼ ξ(z)ᵀ Y ξ(z))`, `ξ(z') = Xᵀ ξ(z)`, for every
trace-class `T`. -/
def IsGaussianChannelWith (X Y : Matrix (Fin 2) (Fin 2) ℝ) (G : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ) :
    Prop :=
  IsChannel G ∧ ∀ T, IsTraceClass T → ∀ z : ℂ,
    chi (G T) z = chi T (xiInv (X.transpose.mulVec (xi z))) *
      Complex.exp (-(1 / 4 : ℂ) * (((xi z) ⬝ᵥ (Y.mulVec (xi z)) : ℝ) : ℂ))

/-- `N` is a **linear bosonic channel** with scaling function `f` and real-linear transformation
`L` (Eq. (8)): `N†(D_z) = f(z) D_{L(z)}`, i.e. `χ_{N(T)}(z) = f(z) χ_T(L(z))` for all trace-class
`T` and all `z`. -/
def IsLinearChannel (N : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ) (f : ℂ → ℂ) (L : ℂ →ₗ[ℝ] ℂ) : Prop :=
  IsChannel N ∧ ∀ T, IsTraceClass T → ∀ z : ℂ, chi (N T) z = f z * chi T (L z)

/-- The two input operators of Eq. (13): `E₀ = |0⟩⟨1| + |1⟩⟨0|`, `E₁ = −i|0⟩⟨1| + i|1⟩⟨0|`. -/
def inputE : Fin 2 → Matrix ℕ ℕ ℂ :=
  ![ketBra 0 1 + ketBra 1 0, (-Complex.I) • ketBra 0 1 + Complex.I • ketBra 1 0]

/-- The matrix `X` of Eq. (13): `X_{jk} = (1/√2) Tr[R_j N(E_k)]` (real for a channel). -/
def gaussX (N : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun j k => (trR (N (inputE k)) j).re / Real.sqrt 2

/-- The matrix `Y = V − XXᵀ` of Eq. (13), `V = γ(N(|0⟩⟨0|))`. -/
def gaussY (N : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  covMat (N vac) - gaussX N * (gaussX N).transpose

/-- The hypotheses of Theorem 1: `N` is a single-mode channel, `N(|0⟩⟨0|)` is centered with finite
second-order moment `Tr[N(|0⟩⟨0|) a†a] < ∞`, and `N(|1⟩⟨0|)` has a finite first-order moment. -/
def CLTHypotheses (N : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ) : Prop :=
  IsChannel N ∧ IsCentered (N vac) ∧ moment 2 (N vac) < ∞ ∧ HasFiniteFirstMoment (N (ketBra 1 0))

/-- The replacement channel `N_ρ(T) = Tr[T] ρ`. -/
def replaceCh (ρ : Matrix ℕ ℕ ℂ) : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ := fun T => trace T • ρ

/-- The additive-noise channel `N_W(T) = ∫ D_ω T D_ω† dμ_W(ω)` (Eq. (11)) for the law `μ` of a
`ℂ`-valued random variable `W` (entrywise Bochner integral). -/
def addNoise (μ : Measure ℂ) : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ := fun T k l =>
  ∫ ω, mmul (mmul (disp ω) T) (disp ω).conjTranspose k l ∂μ

/-- The law of `W^{⊞n} = (W₁ + ⋯ + Wₙ)/√n` for i.i.d. copies `Wᵢ` with law `μ`. -/
def noiseConv (μ : Measure ℂ) (n : ℕ) : Measure ℂ :=
  (Measure.pi fun _ : Fin n => μ).map (fun w => (∑ i, w i) / ((Real.sqrt n : ℝ) : ℂ))

/-- Symplectic characteristic function of `W`: `χ_W(z) = E[e^{z W̄ − z̄ W}]`. -/
def noiseChar (μ : Measure ℂ) (z : ℂ) : ℂ := ∫ ω, Complex.exp (z * conj ω - conj z * ω) ∂μ

/-- Covariance matrix of the real vector `(Re W, Im W)` under the law `μ`. -/
def lawCov (μ : Measure ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let c : Fin 2 → ℂ → ℝ := ![Complex.re, Complex.im]
  fun i j => ∫ ω, (c i ω - ∫ ω', c i ω' ∂μ) * (c j ω - ∫ ω', c j ω' ∂μ) ∂μ

/-- `ν` is the law of a centered complex Gaussian random variable whose real vector
`(Re W, Im W)` has covariance matrix `S` (possibly degenerate): a probability measure with
`E[exp(i(t₀ Re W + t₁ Im W))] = exp(−½ tᵀSt)`. -/
def IsCenteredGaussianLaw (ν : Measure ℂ) (S : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ t : Fin 2 → ℝ,
    ∫ w, Complex.exp (Complex.I * ((t 0 * w.re + t 1 * w.im : ℝ) : ℂ)) ∂ν =
      Complex.exp (-(1 / 2 : ℂ) * ((t ⬝ᵥ S.mulVec t : ℝ) : ℂ))

/-- `p` is a probability density on `[0, 2π]`. -/
def IsPhaseDensity (p : ℝ → ℝ) : Prop :=
  (∀ θ ∈ Set.Icc 0 (2 * Real.pi), 0 ≤ p θ) ∧ IntervalIntegrable p volume 0 (2 * Real.pi) ∧
    ∫ θ in (0)..(2 * Real.pi), p θ = 1

/-- The bosonic dephasing channel `N_p(T) = ∫₀^{2π} e^{iθa†a} T e^{−iθa†a} p(θ) dθ`, in the Fock
basis: `⟨k|N_p(T)|l⟩ = ∫₀^{2π} e^{iθk} T_{kl} e^{−iθl} p(θ) dθ`. -/
def dephase (p : ℝ → ℝ) : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ := fun T k l =>
  ∫ θ in (0)..(2 * Real.pi),
    Complex.exp (Complex.I * θ * k) * T k l * Complex.exp (-(Complex.I * θ * l)) * (p θ : ℂ)

/-- `Φ_p(k) = ∫₀^{2π} e^{iθk} p(θ) dθ`, `k ∈ ℤ`. -/
def dephChar (p : ℝ → ℝ) (k : ℤ) : ℂ :=
  ∫ θ in (0)..(2 * Real.pi), Complex.exp (Complex.I * θ * k) * (p θ : ℂ)

/-- Rotation matrix by the angle `φ`. -/
def rot (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ]

end BosonicChannelCLT.Main


