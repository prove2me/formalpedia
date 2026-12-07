-- Prove2me | Definitions.hex_31.hex_d6.Def_LossyGBS_Reset
-- name    : LossyGBS_Reset
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:24.932282+00:00
-- url     : https://prove2.me/theorems/31d601f1-a5d1-59dd-92e1-5a1dc0c86bb1
-- title:
--   Photon subtraction, characteristic functions, the reset error $e_i$ and the constants $C_*$, $A_{r,\eta}$, $C_{3,0}(r)$, $C_3(r)$, $A_r$, $B_r$
-- statement:
--   **Photon subtraction.** For an operator $\rho$ on $\ell^2(\mathbb N^M)$ and a covariance perturbation $K$, let $\lambda_i=\tfrac12\operatorname{Tr}(\Pi_iK)$ and
--   $$\rho_i^-=\frac{b_i\rho b_i^\dagger}{\lambda_i},\qquad \langle m|b_i\rho b_i^\dagger|n\rangle=\sqrt{(m_i+1)(n_i+1)}\,\langle m+e_i|\rho|n+e_i\rangle ,$$
--   where $b_i$ is the annihilation operator of output $i$.
--
--   **Characteristic function.** $\chi_\rho(z)=\operatorname{Tr}(\rho\,W(z))$ for $z\in\mathbb R^{2M}$ in the grouped quadrature order; a centered Gaussian state with covariance $\Sigma$ has $\chi_\rho(z)=e^{-z^T\Sigma z/2}$.
--
--   **Reset error.** $e_i=D_{\rm tr}(\rho_i^-,\rho_{G,i})=\tfrac12\|\rho_i^--\rho_{G,i}\|_1$, where $\rho$ is the centered Gaussian with covariance $I/2+K$ and $\rho_{G,i}$ is the centered Gaussian with covariance $I/2+K+\Delta_i$.
--
--   **Constants.**
--   1. $\lambda_-$ is the negative root of $\lambda^3-24\lambda^2-168\lambda+288=0$, and $C_*=(24+8\sqrt{15}-2\lambda_-)/256$.
--   2. $A_{r,\eta}=2C_*/(1/2-\eta d_r)^2$.
--   3. $C_{3,0}(r)=\frac{19683}{200}\big[8n_0^3+\frac{94}{9}n_0^2+\frac{20}{9}n_0\big]$ and $C_3(r)=\max\{C_{3,0}(r),10^3\}$.
--   4. $A_r=n_0^3+\tfrac32n_0m_0^2$, $n_1=2n_0+m_0^2/n_0$, $m_1=3m_0$, $n_2=2n_1+m_1^2/n_1$, and $B_r=n_0n_1n_2/6$.
--
--   These are the local error of one Gaussian replacement and the constants in the error bounds of Theorem 2 and its limits.
--
--   **Formalization Note** $\chi$ is the published `Support50.P14.oscillatorCharacteristic`, re-indexed from interleaved to grouped quadratures as in `BosonicLearn.IsGaussianState`. The trace distance is `BosonicLearn.traceDist`. `lamMinus` is chosen among the negative roots; the milestone Eq. (S14) states that exactly one exists.
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, SM p. 3 (PDF 9: Eqs. (S14)–(S17)), p. 4 (PDF 10: Eq. (S24)), p. 5 (PDF 11: Eq. (S28)), p. 6 (PDF 12: Eqs. (S34)–(S35))

import Mathlib
import Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist

/-!
# Photon subtraction, the Gaussian reset error, and the explicit constants

Lim, arXiv:2610.06526v1, SM Sec. SII C (p. 3, PDF 9: Eqs. (S14)–(S17)), Sec. SII E (pp. 4–5,
PDF 10–11: Eqs. (S24), (S28)), Sec. SIII C (p. 6, PDF 12: Eq. (S37)).

* `subtracted ρ K i = ρ_i^− = b_i ρ b_i† / λ_i`, `λ_i = ½ Tr(Π_i K)`, on `ℓ²(ℕ^M)`:
  `⟨m|b_i ρ b_i†|n⟩ = √((m_i + 1)(n_i + 1)) ⟨m + e_i|ρ|n + e_i⟩`.
* `chi ρ z = χ_ρ(z) = Tr(ρ W(z))`, `z ∈ ℝ^{2M}` in the grouped quadrature order, with the
  convention of the published `Support50.P14.oscillatorCharacteristic` (`W(z) = exp(i z·R)`); a
  centered Gaussian state with covariance `Σ` (vacuum `I/2`) has `χ_ρ(z) = e^{−zᵀΣz/2}`, the
  convention of SM p. 6 (PDF 12).
* `resetError K i = e_i = D_tr(ρ_i^−, ρ_{G,i})`, `D_tr = ½‖·‖₁`, for the centered Gaussian `ρ`
  with covariance `I/2 + K` and the centered Gaussian `ρ_{G,i}` with covariance `I/2 + K + ∆_i`.
* `lamMinus` (the negative root of `λ³ − 24λ² − 168λ + 288`), `Cstar = C_*` (Eq. (S17)),
  `Arη r η = A_{r,η}` (Eq. (S24)), `C30 r = C_{3,0}(r)` (Eq. (S28)), `C3 r = max{C_{3,0}(r), 10³}`.
-/

noncomputable section

open scoped ENNReal Matrix

namespace LossyGBS

attribute [local instance] Classical.propDecidable

open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (oscillatorCharacteristic)

variable {M : ℕ}

/-- The photon-subtracted operator `ρ_i^− = b_i ρ b_i† / λ_i` with `λ_i = ½ Tr(Π_i K)` (p. 3;
SM Eq. (S14)); `b_i` is the annihilation operator of output `i`, so
`⟨m|b_i ρ b_i†|n⟩ = √((m_i + 1)(n_i + 1)) ⟨m + e_i|ρ|n + e_i⟩`. -/
def subtracted (ρ : Matrix (Occupation (Fin M)) (Occupation (Fin M)) ℂ) (K : Cov M) (i : Fin M) :
    Matrix (Occupation (Fin M)) (Occupation (Fin M)) ℂ :=
  fun m n => ((rate K i)⁻¹ : ℂ) *
    ((Real.sqrt (((m i : ℝ) + 1) * ((n i : ℝ) + 1)) : ℝ) : ℂ) *
      ρ (m + Pi.single i 1) (n + Pi.single i 1)

/-- The characteristic function `χ_ρ(z) = Tr(ρ W(z))` for `z ∈ ℝ^{2M}` in the grouped order
(`z (Sum.inl i)` pairs with `q_i`, `z (Sum.inr i)` with `p_i`), via the published interleaved
`oscillatorCharacteristic`; a centered Gaussian with covariance `Σ` has `χ(z) = e^{−zᵀΣz/2}`. -/
def chi (ρ : Matrix (Occupation (Fin M)) (Occupation (Fin M)) ℂ) (z : Quad M → ℝ) : ℂ :=
  oscillatorCharacteristic ρ (fun a => z (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1))

/-- The quadratic form `zᵀ S z`. -/
def quadForm (S : Cov M) (z : Quad M → ℝ) : ℝ :=
  ∑ a, ∑ b, z a * S a b * z b

/-- `e_i = D_tr(ρ_i^−, ρ_{G,i})` (Eq. (S14)): the trace distance between the photon-subtracted
state of the centered Gaussian `ρ` with covariance `I/2 + K` and its Gaussian replacement, the
centered Gaussian with covariance `I/2 + K + ∆_i`. -/
def resetError (K : Cov M) (i : Fin M) : ℝ≥0∞ :=
  BosonicLearn.traceDist (subtracted (gaussState (vacCov M + K)) K i)
    (gaussState (vacCov M + K + jump K i))

/-- The cubic `λ³ − 24λ² − 168λ + 288` of Eq. (S17). -/
def cstarCubic (x : ℝ) : ℝ := x ^ 3 - 24 * x ^ 2 - 168 * x + 288

/-- `λ_−`, the negative root of `λ³ − 24λ² − 168λ + 288 = 0` (Eq. (S17)); `0` if none existed. -/
def lamMinus : ℝ :=
  if h : ∃ x : ℝ, x < 0 ∧ cstarCubic x = 0 then h.choose else 0

/-- `C_* = (24 + 8√15 − 2λ_−)/256` (Eq. (S17)). -/
def Cstar : ℝ := (24 + 8 * Real.sqrt 15 - 2 * lamMinus) / 256

/-- `A_{r,η} = 2C_*/(1/2 − η d_r)²` (Eq. (13), (S24)). -/
def Arη (r η : ℝ) : ℝ := 2 * Cstar / (1 / 2 - η * dr r) ^ 2

/-- `C_{3,0}(r) = (19683/200)[8n₀³ + (94/9)n₀² + (20/9)n₀]` (Eq. (S28)). -/
def C30 (r : ℝ) : ℝ :=
  19683 / 200 * (8 * n0 r ^ 3 + 94 / 9 * n0 r ^ 2 + 20 / 9 * n0 r)

/-- `C₃(r) = max{C_{3,0}(r), 10³}` (SM p. 5, PDF 11). -/
def C3 (r : ℝ) : ℝ := max (C30 r) 1000

/-- `A_r = n₀³ + (3/2) n₀ m₀²`, the leading coefficient of the exact single-mode probability of three
counts, `p_η(3) = A_r η³ + O_r(η⁴)` (Eq. (S34)). -/
def cubicA (r : ℝ) : ℝ := n0 r ^ 3 + 3 / 2 * n0 r * m0 r ^ 2

/-- `n₁ = 2n₀ + m₀²/n₀` (SM p. 6, PDF 12). -/
def resetN1 (r : ℝ) : ℝ := 2 * n0 r + m0 r ^ 2 / n0 r

/-- `m₁ = 3m₀` (SM p. 6, PDF 12). -/
def resetM1 (r : ℝ) : ℝ := 3 * m0 r

/-- `n₂ = 2n₁ + m₁²/n₁` (SM p. 6, PDF 12). -/
def resetN2 (r : ℝ) : ℝ := 2 * resetN1 r + resetM1 r ^ 2 / resetN1 r

/-- `B_r = n₀ n₁ n₂ / 6`, the leading coefficient of the centered sampler's probability of three
counts, `q_η(3) = B_r η³ + O_r(η⁴)` (Eq. (S34), (S35)). -/
def cubicB (r : ℝ) : ℝ := n0 r * resetN1 r * resetN2 r / 6

end LossyGBS


