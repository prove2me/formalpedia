-- Prove2me | Definitions.hex_1e.hex_08.Def_FurrerMinMax_Smooth
-- name    : FurrerMinMax_Smooth
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:19.338375+00:00
-- url     : https://prove2.me/theorems/1e08c619-3741-5cf8-a9f8-3089c8b44ef1
-- title:
--   Purified distance, smooth min- and max-entropy, relative entropy, von Neumann and conditional von Neumann entropy, tensor products and powers
-- statement:
--   - Generalized fidelity on $\mathcal S_\le(H)$: $\bar F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1+\sqrt{(1-\operatorname{tr}\rho)(1-\operatorname{tr}\sigma)}$, purified distance $P(\rho,\sigma)=\sqrt{1-\bar F(\rho,\sigma)^2}$ (Eq. (35)).
--   - For $\varepsilon>0$: $\mathcal B^\varepsilon(\rho_{AB})=\{\tilde\rho\in\mathcal S_\le(H_A\otimes H_B)\mid P(\rho_{AB},\tilde\rho)\le\varepsilon\}$ (Eq. (38)), $H^\varepsilon_{\min}(\rho_{AB}|B)=\sup_{\tilde\rho\in\mathcal B^\varepsilon}H_{\min}(\tilde\rho|B)$ (Eq. (36)) and $H^\varepsilon_{\max}(\rho_{AB}|B)=\inf_{\tilde\rho\in\mathcal B^\varepsilon}H_{\max}(\tilde\rho|B)$ (Eq. (37)), in $[-\infty,+\infty]$.
--   - Relative entropy (Eq. (40)) of $\rho,\sigma\in\tau_1^+(H)$ with orthonormal eigenbases $\rho|a_j\rangle=a_j|a_j\rangle$, $\sigma|b_k\rangle=b_k|b_k\rangle$:
--     $$H(\rho\|\sigma)=\frac1{\ln2}\sum_{j,k}|\langle a_j|b_k\rangle|^2\,(a_j\ln a_j-a_j\ln b_k+b_k-a_j)\in[0,\infty],$$
--     with $0\ln0=0$ and $-a\ln0=+\infty$ for $a>0$; it does not depend on the eigenbases (taken as the supremum over all of them).
--   - Von Neumann entropy $H(\rho)=\sum_j-a_j\log_2a_j\in[0,\infty]$ of a state (eigenvalues $a_j$), and for $H(\rho_A)<\infty$ the conditional von Neumann entropy $H(\rho_{AB}|B)=H(\rho_A)-H(\rho_{AB}\|\rho_A\otimes\rho_B)$ (Eq. (41)).
--   - $\rho_{AB}\otimes\rho_{A'B'}$ on $H_{AA'}\otimes H_{BB'}=\ell^2((\alpha\times\alpha')\times(\beta\times\beta'))$; $\operatorname{tr}_C\rho_{ABC}$ for $\rho_{ABC}$ on $H_A\otimes H_{BC}=\ell^2(\alpha\times(\beta\times\gamma))$; $\rho_{AB}^{\otimes n}$ on $H_A^{\otimes n}\otimes H_B^{\otimes n}=\ell^2((\mathrm{Fin}\,n\to\alpha)\times(\mathrm{Fin}\,n\to\beta))$, regrouped so that $B^n$ is the conditioning system.
--
--   **Formalization Note** The page writes (40) with the binary logarithm. With $\log_2$ a summand $a\log a-a\log b+b-a$ can be negative (e.g. $a=1$, $b=1.5$), so the printed infinite double sum is not evidently well defined; the definition uses Lindblad's natural-log formula, whose summands are nonnegative, divided by $\ln2$ (bits). The two differ by $(1-1/\ln2)(\operatorname{tr}\sigma-\operatorname{tr}\rho)$, which vanishes for $H(\rho_{AB}\|\rho_A\otimes\rho_B)$ in (41), the only use in the paper. The von Neumann entropy is used only for states, whose eigenvalues lie in $[0,1]$.
-- source:
--   F. Furrer, J. Åberg, R. Renner, Min- and Max-Entropy in Infinite Dimensions, arXiv:1004.1386v2, Definition 5 and Eqs. (35)-(38), pp. 9-10; Eqs. (40)-(41), p. 10; Propositions 2, 3, 8, pp. 4-5, 11

import Mathlib
import Definitions.hex_95.hex_47.Def_FurrerMinMax_Operational

set_option autoImplicit false

open scoped ENNReal InnerProductSpace

/-!
# Smooth entropies, relative entropy, conditional von Neumann entropy, tensor products

Sections III, V and VI of Furrer, Åberg, Renner, *Min- and Max-Entropy in Infinite Dimensions*,
arXiv:1004.1386v2: Definition 5 and Eqs. (35)-(38) (pp. 9-10), Eqs. (40)-(41) (p. 10), the tensor
products of Proposition 2 (p. 4), Proposition 3 (p. 5) and Section VI (pp. 10-12).

* `genFid ρ σ = F̄(ρ, σ) = ‖√ρ √σ‖₁ + √((1 − tr ρ)(1 − tr σ))` and
  `purDist ρ σ = P(ρ, σ) = √(1 − F̄(ρ, σ)²)` on `S_≤(H)` (Eq. (35)).
* `ball ε ρ = B^ε(ρ) = {ρ̃ ∈ S_≤(H_A ⊗ H_B) | P(ρ, ρ̃) ≤ ε}` (Eq. (38)),
  `HminSmooth ε ρ = H^ε_min(ρ_AB|B) = sup_{ρ̃ ∈ B^ε(ρ)} H_min(ρ̃|B)` (Eq. (36)) and
  `HmaxSmooth ε ρ = H^ε_max(ρ_AB|B) = inf_{ρ̃ ∈ B^ε(ρ)} H_max(ρ̃|B)` (Eq. (37)), in `[−∞, +∞]`.
* `IsEigenbasis e lam T`: `e` is an orthonormal basis of `H` with `T e_j = lam_j e_j`.
* `relEnt ρ σ = H(ρ‖σ) ∈ [0, ∞]` (Eq. (40)) for `ρ, σ ∈ τ₁⁺(H)` with eigen-decompositions
  `ρ = Σ_j a_j |a_j⟩⟨a_j|`, `σ = Σ_k b_k |b_k⟩⟨b_k|`:
  `H(ρ‖σ) = (1/ln 2) Σ_{jk} |⟨a_j|b_k⟩|² (a_j ln a_j − a_j ln b_k + b_k − a_j)` (Lindblad's formula
  in bits; every summand is `≥ 0`, `0 ln 0 = 0`, `−a ln 0 = +∞` for `a > 0`). The value does not
  depend on the eigenbases; it is written as the supremum over all of them.
* `vnEnt ρ = H(ρ) = Σ_j −a_j log a_j ∈ [0, ∞]` (bits) for a state `ρ` (eigenvalues `a_j ∈ [0, 1]`).
* `condEnt ρ = H(ρ_AB|B) = H(ρ_A) − H(ρ_AB‖ρ_A ⊗ ρ_B)` (Eq. (41)), used for `H(ρ_A) < ∞`.
* `tensorAB ρ ρ' = ρ_AB ⊗ ρ_A'B'` on `ℓ²((α × α') × (β × β'))`, i.e. on `H_{AA'} ⊗ H_{BB'}`.
* `ptrC3 ρ = tr_C ρ_ABC` for `ρ_ABC` on `ℓ²(α × (β × γ)) = H_A ⊗ H_{BC}`.
* `tpow n ρ = ρ_AB^{⊗n}` on `ℓ²((Fin n → α) × (Fin n → β)) = H_A^{⊗n} ⊗ H_B^{⊗n}` (regrouped so
  that `B^n` is the right factor).
-/

noncomputable section

namespace FurrerMinMax

variable {α β γ α' β' : Type*}

/-- Generalized fidelity `F̄(ρ, σ) = ‖√ρ √σ‖₁ + √((1 − tr ρ)(1 − tr σ))` on `S_≤(H)`. -/
def genFid {ι : Type*} (ρ σ : Op ι) : ℝ :=
  (fidelity ρ σ).toReal + Real.sqrt ((1 - (trPos ρ).toReal) * (1 - (trPos σ).toReal))

/-- Purified distance `P(ρ, σ) = √(1 − F̄(ρ, σ)²)` (Eq. (35)). -/
def purDist {ι : Type*} (ρ σ : Op ι) : ℝ := Real.sqrt (1 - genFid ρ σ ^ 2)

/-- Smoothing set `B^ε(ρ) = {ρ̃ ∈ S_≤(H) | P(ρ, ρ̃) ≤ ε}` (Eq. (38)). -/
def ball {ι : Type*} (ε : ℝ) (ρ : Op ι) : Set (Op ι) :=
  {ρ' | IsSubState ρ' ∧ purDist ρ ρ' ≤ ε}

/-- Smooth min-entropy `H^ε_min(ρ_AB|B) = sup_{ρ̃ ∈ B^ε(ρ_AB)} H_min(ρ̃_AB|B)` (Eq. (36)). -/
def HminSmooth (ε : ℝ) (ρ : Op (α × β)) : EReal := ⨆ ρ' ∈ ball ε ρ, HminB ρ'

/-- Smooth max-entropy `H^ε_max(ρ_AB|B) = inf_{ρ̃ ∈ B^ε(ρ_AB)} H_max(ρ̃_AB|B)` (Eq. (37)). -/
def HmaxSmooth (ε : ℝ) (ρ : Op (α × β)) : EReal := ⨅ ρ' ∈ ball ε ρ, Hmax ρ'

/-- `e` is an orthonormal eigenbasis of `T` with eigenvalues `lam`. -/
def IsEigenbasis {ι : Type*} (e : HilbertBasis ι ℂ (Hil ι)) (lam : ι → ℝ) (T : Op ι) : Prop :=
  ∀ j, T (e j) = ((lam j : ℝ) : ℂ) • e j

/-- The summand `a ln a − a ln b + b − a ∈ [0, ∞]` of Eq. (40) (`0 ln 0 = 0`; `+∞` if `a > 0 = b`). -/
def klTerm (a b : ℝ) : ℝ≥0∞ :=
  if 0 < a ∧ b = 0 then ⊤ else ENNReal.ofReal (a * Real.log a - a * Real.log b + b - a)

/-- Relative entropy `H(ρ‖σ) = (1/ln 2) Σ_{jk} |⟨a_j|b_k⟩|² (a_j ln a_j − a_j ln b_k + b_k − a_j)`
(Eq. (40), in bits) for `ρ, σ ∈ τ₁⁺(H)`; independent of the eigenbases. -/
def relEnt {ι : Type*} (ρ σ : Op ι) : ℝ≥0∞ :=
  ⨆ (e : HilbertBasis ι ℂ (Hil ι)) (f : HilbertBasis ι ℂ (Hil ι)) (a : ι → ℝ) (b : ι → ℝ)
      (_ : IsEigenbasis e a ρ ∧ IsEigenbasis f b σ),
    (∑' p : ι × ι, ENNReal.ofReal (‖⟪e p.1, f p.2⟫_ℂ‖ ^ 2) * klTerm (a p.1) (b p.2)) /
      ENNReal.ofReal (Real.log 2)

/-- Von Neumann entropy `H(ρ) = Σ_j −a_j log₂ a_j ∈ [0, ∞]` of a state; independent of the
eigenbasis. -/
def vnEnt {ι : Type*} (ρ : Op ι) : ℝ≥0∞ :=
  ⨆ (e : HilbertBasis ι ℂ (Hil ι)) (a : ι → ℝ) (_ : IsEigenbasis e a ρ),
    ∑' j, ENNReal.ofReal (Real.negMulLog (a j) / Real.log 2)

/-- Conditional von Neumann entropy `H(ρ_AB|B) = H(ρ_A) − H(ρ_AB‖ρ_A ⊗ ρ_B)` (Eq. (41)). -/
def condEnt (ρ : Op (α × β)) : EReal :=
  (vnEnt (ptrR ρ) : EReal) - (relEnt ρ (kron (ptrR ρ) (ptrL ρ)) : EReal)

/-- `ρ_AB ⊗ ρ_A'B'` on `H_{AA'} ⊗ H_{BB'} = ℓ²((α × α') × (β × β'))`. -/
def tensorAB (ρ : Op (α × β)) (ρ' : Op (α' × β')) : Op ((α × α') × (β × β')) :=
  ofEntries fun p q =>
    entry ρ (p.1.1, p.2.1) (q.1.1, q.2.1) * entry ρ' (p.1.2, p.2.2) (q.1.2, q.2.2)

/-- `tr_C ρ_ABC` for `ρ_ABC` on `H_A ⊗ H_{BC} = ℓ²(α × (β × γ))`. -/
def ptrC3 (ρ : Op (α × (β × γ))) : Op (α × β) :=
  ofEntries fun p q => ∑' c : γ, entry ρ (p.1, (p.2, c)) (q.1, (q.2, c))

/-- `ρ_AB^{⊗n}` on `H_A^{⊗n} ⊗ H_B^{⊗n} = ℓ²((Fin n → α) × (Fin n → β))`. -/
def tpow (n : ℕ) (ρ : Op (α × β)) : Op ((Fin n → α) × (Fin n → β)) :=
  ofEntries fun p q => ∏ i, entry ρ (p.1 i, p.2 i) (q.1 i, q.2 i)

end FurrerMinMax


