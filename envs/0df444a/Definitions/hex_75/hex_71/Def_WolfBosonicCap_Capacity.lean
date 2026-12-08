-- Prove2me | Definitions.hex_75.hex_71.Def_WolfBosonicCap_Capacity
-- name    : WolfBosonicCap_Capacity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:50.643473+00:00
-- url     : https://prove2.me/theorems/7571ee30-3ff2-5983-857f-9be5d35a7b50
-- title:
--   Entropy in bits, coherent information $J(\rho,T)$, quantum capacity $Q(T)$ of Eq. (7) and $\max\{0,\log_2|\eta|-\log_2|1-\eta|\}$
-- statement:
--   1. **Entropy.** $S(\rho)=-\operatorname{tr}\rho\log_2\rho\in[0,\infty]$ is the von Neumann entropy in bits: the published entropy in nats divided by $\ln2$.
--   2. **Coherent information (Eq. (8)).** $J(\rho,T)=S(T(\rho))-S((T\otimes\mathrm{id})(\psi))$, where $\psi$ is a purification of $\rho$. It is written as $I(\rho,T)-S(\rho)$ with the quantum mutual information
--   $$I(\rho,T)=D\big((T\otimes\mathrm{id})(\psi)\,\big\|\,T(\rho)\otimes\rho_R\big)=S(T(\rho))+S(\rho)-S((T\otimes\mathrm{id})(\psi)).$$
--   The two forms agree whenever the entropies are finite. The mutual-information form is finite for every input of finite entropy.
--   3. **Quantum capacity (Eq. (7)).** $Q(T)=\lim_{n\to\infty}\frac1n\sup_\rho J(\rho,T^{\otimes n})\in[0,\infty]$. The supremum runs over input states with finite second moments. The sequence $a_n=\sup_\rho J(\rho,T^{\otimes n})$ is superadditive, so the limit equals $\sup_{n\ge1}a_n/n$, which is the form used.
--   4. **Gaussian entropy.** $S(\gamma)$ is the entropy of the centered Gaussian state with covariance matrix $\gamma$.
--   5. **Eq. (12).** $\max\{0,\log_2|\eta|-\log_2|1-\eta|\}$ in the extended reals, with $\log_20=-\infty$. Its value is $+\infty$ at $\eta=1$ and $0$ at $\eta=0$.
--
--   **Formalization Note** All values are extended reals (`EReal`). The paper takes Eq. (7) from [2]; the mission uses it as the definition of $Q$ in every statement.
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, p. 3 Eqs. (7), (8), (12); p. 2 (S(Γ_A) − S(Γ))

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_43.hex_5e.Def_WolfBosonicCap_PhaseSpace
import Definitions.hex_e0.hex_d7.Def_WolfBosonicCap_Moments
import Definitions.hex_d3.hex_a1.Def_WolfBosonicCap_Composite

/-!
# Entropy in bits, coherent information and the quantum capacity of Eq. (7)

Wolf, Pérez-García, Giedke, *Quantum Capacities of Bosonic Channels*, arXiv:quant-ph/0606132v1,
p. 3, Eqs. (7), (8), (12); p. 2 (`S(Γ_A) − S(Γ)`).

* `entropyBits ρ = S(ρ)` in bits: the published `Frontier18.P01.homogeneousEntropy` (the von
  Neumann entropy `−tr ρ log ρ ∈ [0, ∞]` of a density operator, in nats) divided by `log 2`.
* `cohInfo ρ T = J(ρ, T)` (Eq. (8)) in bits, as an extended real. The paper's
  `S(T(ρ)) − S((T ⊗ id)(ψ))`, `ψ` a purification of `ρ`, is written as
  `I(ρ, T) − S(ρ)` with `I(ρ, T) = S(T(ρ)) + S(ρ) − S((T ⊗ id)(ψ))` the quantum mutual
  information `D((T ⊗ id)(ψ) ‖ T(ρ) ⊗ ρ)` (published `Frontier18.P01.mutualInformation`). The two
  agree whenever the entropies are finite; the mutual-information form is the standard
  (Holevo–Shirokov) extension, finite for every input of finite entropy (`I ≤ 2S(ρ)`), so no
  `∞ − ∞` occurs for inputs with finite second moments.
* `qCap T = Q(T)` (Eq. (7)): `lim_n (1/n) sup_ρ J(ρ, T^{⊗n})`, the supremum over input states with
  finite second moments. The sequence `a_n = sup_ρ J(ρ, T^{⊗n}) ≥ 0` is superadditive (product
  inputs), so by Fekete's lemma the limit exists in `[0, ∞]` and equals `sup_{n ≥ 1} a_n / n`,
  which is the form used here.
* `gaussEntropy γ = S(γ)`: the entropy (bits) of the centered Gaussian state with covariance
  matrix `γ`.
* `capFormula η = max{0, log₂|η| − log₂|1 − η|}` (Eq. (12)) in the extended reals, with
  `log₂ 0 = −∞`: `+∞` at `η = 1`, `0` at `η = 0`.
-/

noncomputable section

open scoped ENNReal
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity)
open QAlgorithms.Papers.Independent.Frontier18.P01 (homogeneousEntropy mutualInformation)

namespace WolfBosonicCap

attribute [local instance] Classical.propDecidable

/-- The conversion factor `1/ln 2` from nats to bits. -/
def bitsPerNat : EReal := (((Real.log 2)⁻¹ : ℝ) : EReal)

/-- Von Neumann entropy in bits, `S(ρ) = −tr ρ log₂ ρ ∈ [0, ∞]`. -/
def entropyBits {I : Type} (ρ : Matrix I I ℂ) : EReal :=
  bitsPerNat * ((homogeneousEntropy ρ : ℝ≥0∞) : EReal)

/-- Coherent information `J(ρ, T) = S(T(ρ)) − S((T ⊗ id)(ψ))` (Eq. (8)) in bits, in the form
`I(ρ, T) − S(ρ)`. -/
def cohInfo {I J : Type} (ρ : Matrix I I ℂ) (T : Matrix I I ℂ → Matrix J J ℂ) : EReal :=
  bitsPerNat * (((mutualInformation ρ T : ℝ≥0∞) : EReal) - ((homogeneousEntropy ρ : ℝ≥0∞) : EReal))

/-- The quantum capacity of Eq. (7), `Q(T) = lim_n (1/n) sup_ρ J(ρ, T^{⊗n})` (written as
`sup_{n ≥ 1}`, equal by Fekete's lemma), the inner supremum over input density operators with
finite second moments. -/
def qCap {A A' : Type} [Fintype A] [Fintype A'] (T : Op A → Op A') : EReal :=
  ⨆ (n : ℕ) (_ : 0 < n), (((n : ℝ)⁻¹ : ℝ) : EReal) *
    ⨆ (ρ : Op (Σ _ : Fin n, A)) (_ : IsDensity ρ ∧ HasFiniteSecondMoments ρ),
      cohInfo ρ (tensorPow T n)

/-- `S(γ)`: entropy in bits of the centered Gaussian state with covariance matrix `γ`. -/
def gaussEntropy {A : Type} [Fintype A] (γ : Matrix (Phase A) (Phase A) ℝ) : EReal :=
  entropyBits (gaussState 0 γ)

/-- `max{0, log₂|η| − log₂|1 − η|}` (Eq. (12)) with `log₂ 0 = −∞`. -/
def capFormula (η : ℝ) : EReal :=
  if η = 1 then ⊤ else if η = 0 then 0 else
    max 0 (((Real.logb 2 |η| - Real.logb 2 |1 - η|) : ℝ) : EReal)

end WolfBosonicCap


