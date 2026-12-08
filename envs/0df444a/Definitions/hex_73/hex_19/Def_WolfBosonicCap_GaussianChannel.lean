-- Prove2me | Definitions.hex_73.hex_19.Def_WolfBosonicCap_GaussianChannel
-- name    : WolfBosonicCap_GaussianChannel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:09.618775+00:00
-- url     : https://prove2.me/theorems/7319a878-291b-5c40-b20b-2db13b73357f
-- title:
--   Gaussian channels $(X,Y)$, symplectic dilations $S=(A\,B;C\,D)$ and the matrices of Eqs. (14)–(17)
-- statement:
--   1. **Gaussian channels (Eq. (2)).** A channel $T$ from the modes $M$ to the modes $M'$ is Gaussian with real matrices $X$ ($2N\times2N'$) and $Y$ ($2N'\times2N'$) if its dual maps $W_\xi\mapsto W_{X\xi}\,e^{-\frac14\xi\cdot Y\xi}$. Equivalently, for every trace-class $\rho$,
--   $$\chi_{T(\rho)}(\xi)=\chi_\rho(X\xi)\,e^{-\frac14\xi\cdot Y\xi}.$$
--   On covariance matrices it acts as $\gamma\mapsto X^T\gamma X+Y$.
--   2. **Symplectic dilation (p. 4).** The environment has $N_E$ modes in the vacuum ($\gamma_E=\mathbb 1$) and the system has $N_S$ modes. The dilation is $S=\begin{pmatrix}A&B\\C&D\end{pmatrix}$, environment first, with $S(\sigma_E\oplus\sigma_S)S^T=\sigma_E\oplus\sigma_S$ (footnote [15]). $S$ is **passive** if in addition $SS^T=\mathbb 1$. In the convention of p. 4 the channel is $\gamma\mapsto D\gamma D^T+CC^T$ ($X=D$, $Y=C\gamma_EC^T$); in the convention of Eq. (2) it is the Gaussian channel with matrices $(D^T,CC^T)$.
--   3. **Degradability matrices**, with $X=D$ and $Y=CC^T$:
--      - $K=C^TD^{-T}\sigma D^{-1}C$;
--      - (14): $(\mathbb 1+i\sigma)-K(\mathbb 1+i\sigma)K^T$, a complex Hermitian matrix;
--      - (15): $(2X\sigma X^T\sigma^T-\mathbb 1)Y$;
--      - (16): $Z-Z^T$ and (17): $Z+Z^T+Y$, where $Z=X\sigma X^T\sigma Y$.
--
--   **Formalization Note** No physicality inequality is bundled into Gaussian channels. Complete positivity is part of being a channel, and the condition (13) on $X,Y$ is a consequence ([7]).
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, p. 1 Eq. (2); p. 4 (dilation, Eqs. (13)–(17)); p. 5 footnotes [15], [16]

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_43.hex_5e.Def_WolfBosonicCap_PhaseSpace

/-!
# Gaussian channels, symplectic dilations and the matrices of the degradability conditions

Wolf, Pérez-García, Giedke, *Quantum Capacities of Bosonic Channels*, arXiv:quant-ph/0606132v1,
p. 1 Eq. (2); p. 4 (symplectic dilation `S = (A B; C D)`, footnote [15], Eqs. (13)–(17)).

* `IsGaussianChannel X Y T` (Eq. (2)): `T` is a channel (completely positive, trace preserving on
  trace class: the published `Dependency50.P33.IsTraceClassChannel`) from the modes `M` to the
  modes `M'` whose dual maps `W_ξ ↦ W_{Xξ} e^{−¼ ξ·Yξ}`, i.e. `χ_{T(ρ)}(ξ) = χ_ρ(Xξ) e^{−¼ ξ·Yξ}`
  for every trace-class `ρ`. On covariance matrices `γ ↦ XᵀγX + Y` (Eq. (2) convention: `X` maps
  output phase space to input phase space).
* `IsGaussian T`: `T` is a Gaussian channel for some `X`, `Y`.
* Dilation (p. 4): environment modes `E` (in the vacuum, `γ_E = 𝟙`), system modes `S`;
  `dilForm E S = σ_E ⊕ σ_S`; `IsSymplecticDilation A B C D`: `S = (A B; C D)` (environment block
  first) satisfies `SσSᵀ = σ` (footnote [15]); `IsPassiveDilation`: moreover `SSᵀ = 𝟙` (passive,
  number preserving). The channel of the dilation is `γ ↦ DγDᵀ + CCᵀ` (p. 4 convention, `X = D`,
  `Y = CγECᵀ = CCᵀ`), i.e. `IsGaussianChannel Dᵀ (C Cᵀ) T` in the Eq. (2) convention; its
  conjugate is `γ ↦ BγBᵀ + AAᵀ`.
* `degK C D = K = CᵀD⁻ᵀσD⁻¹C` and the matrices of (14)–(17), with `X = D`, `Y = CCᵀ`:
  `mat14 = (𝟙 + iσ) − K(𝟙 + iσ)Kᵀ` (complex), `mat15 = (2XσXᵀσᵀ − 𝟙)Y`,
  `mat16 = Z − Zᵀ`, `mat17 = Z + Zᵀ + Y` with `Z = XσXᵀσY`.
-/

noncomputable section

open Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsTraceClassChannel)

namespace WolfBosonicCap

attribute [local instance] Classical.propDecidable

/-- `T` is the Gaussian channel with matrices `(X, Y)` of Eq. (2): a channel with
`χ_{T(ρ)}(ξ) = χ_ρ(Xξ) exp(−¼ ξ·Yξ)` for all trace-class `ρ` and all `ξ`. -/
def IsGaussianChannel {M M' : Type} [Fintype M] [Fintype M']
    (X : Matrix (Phase M) (Phase M') ℝ) (Y : Matrix (Phase M') (Phase M') ℝ)
    (T : Op M → Op M') : Prop :=
  IsTraceClassChannel T ∧ ∀ ρ : Op M, IsTraceClass ρ → ∀ ξ : Phase M' → ℝ,
    charFun (T ρ) ξ = charFun ρ (X.mulVec ξ) *
      Complex.exp (-(1 / 4 : ℂ) * ((ξ ⬝ᵥ Y.mulVec ξ : ℝ) : ℂ))

/-- `T` is a Gaussian channel (Eq. (2)) for some matrices `X`, `Y`. -/
def IsGaussian {M M' : Type} [Fintype M] [Fintype M'] (T : Op M → Op M') : Prop :=
  ∃ (X : Matrix (Phase M) (Phase M') ℝ) (Y : Matrix (Phase M') (Phase M') ℝ),
    IsGaussianChannel X Y T

variable {E S : Type} [Fintype E] [Fintype S]

/-- The symplectic form `σ_E ⊕ σ_S` of environment and system. -/
def dilForm (E S : Type) : Matrix (Phase E ⊕ Phase S) (Phase E ⊕ Phase S) ℝ :=
  fromBlocks (symplecticForm E) 0 0 (symplecticForm S)

/-- `S = (A B; C D)` is symplectic, `SσSᵀ = σ` (footnote [15]); environment block first. -/
def IsSymplecticDilation (A : Matrix (Phase E) (Phase E) ℝ) (B : Matrix (Phase E) (Phase S) ℝ)
    (C : Matrix (Phase S) (Phase E) ℝ) (D : Matrix (Phase S) (Phase S) ℝ) : Prop :=
  fromBlocks A B C D * dilForm E S * (fromBlocks A B C D)ᵀ = dilForm E S

/-- `S = (A B; C D)` is symplectic and orthogonal: a passive (number preserving) operation. -/
def IsPassiveDilation (A : Matrix (Phase E) (Phase E) ℝ) (B : Matrix (Phase E) (Phase S) ℝ)
    (C : Matrix (Phase S) (Phase E) ℝ) (D : Matrix (Phase S) (Phase S) ℝ) : Prop :=
  IsSymplecticDilation A B C D ∧ fromBlocks A B C D * (fromBlocks A B C D)ᵀ = 1

/-- `K = Cᵀ D⁻ᵀ σ D⁻¹ C` (Eq. (14)). -/
def degK (C : Matrix (Phase S) (Phase E) ℝ) (D : Matrix (Phase S) (Phase S) ℝ) :
    Matrix (Phase E) (Phase E) ℝ :=
  Cᵀ * (D⁻¹)ᵀ * symplecticForm S * D⁻¹ * C

/-- The matrix `(𝟙 + iσ) − K(𝟙 + iσ)Kᵀ` of Eq. (14) (complex, Hermitian). -/
def mat14 (C : Matrix (Phase S) (Phase E) ℝ) (D : Matrix (Phase S) (Phase S) ℝ) :
    Matrix (Phase E) (Phase E) ℂ :=
  let P : Matrix (Phase E) (Phase E) ℂ := 1 + Complex.I • (symplecticForm E).map Complex.ofReal
  let K : Matrix (Phase E) (Phase E) ℂ := (degK C D).map Complex.ofReal
  P - K * P * Kᵀ

/-- The matrix `(2XσXᵀσᵀ − 𝟙)Y` of Eq. (15), `X = D`, `Y = CCᵀ`. -/
def mat15 (C : Matrix (Phase S) (Phase E) ℝ) (D : Matrix (Phase S) (Phase S) ℝ) :
    Matrix (Phase S) (Phase S) ℝ :=
  ((2 : ℝ) • (D * symplecticForm S * Dᵀ * (symplecticForm S)ᵀ) - 1) * (C * Cᵀ)

/-- `Z = XσXᵀσY`, `X = D`, `Y = CCᵀ` (Eqs. (16), (17)). -/
def matZ (C : Matrix (Phase S) (Phase E) ℝ) (D : Matrix (Phase S) (Phase S) ℝ) :
    Matrix (Phase S) (Phase S) ℝ :=
  D * symplecticForm S * Dᵀ * symplecticForm S * (C * Cᵀ)

/-- The matrix `(XσXᵀσY) − (XσXᵀσY)ᵀ` of Eq. (16). -/
def mat16 (C : Matrix (Phase S) (Phase E) ℝ) (D : Matrix (Phase S) (Phase S) ℝ) :
    Matrix (Phase S) (Phase S) ℝ :=
  matZ C D - (matZ C D)ᵀ

/-- The matrix `(XσXᵀσY) + (XσXᵀσY)ᵀ + Y` of Eq. (17). -/
def mat17 (C : Matrix (Phase S) (Phase E) ℝ) (D : Matrix (Phase S) (Phase S) ℝ) :
    Matrix (Phase S) (Phase S) ℝ :=
  matZ C D + (matZ C D)ᵀ + C * Cᵀ

end WolfBosonicCap


