-- Prove2me | Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting
-- name    : FBConverseQC_HypothesisTesting
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:50.250337+00:00
-- url     : https://prove2.me/theorems/12d44113-ac36-5807-bb37-e9a3265db7d4
-- title:
--   Restricted hypothesis testing: $\beta_\epsilon$, $\beta^{\mathbf{ALL}}_\epsilon$, $\beta^\Omega_\epsilon$, $\beta^\Omega_\epsilon(\mathcal E,\rho_A)$, $\beta^*$, $\chi_\epsilon$, SDP feasible sets
-- statement:
--   * **Definition 1**: $\beta_\epsilon(P^{(0)}\|P^{(1)})=\min\sum_rP^{(1)}(r)T(r)$ over $T:R\to[0,1]$ with type-I error $1-\sum_rP^{(0)}(r)T(r)\le\epsilon$.
--   * **Definition 2**: $\beta^{\mathbf{ALL}}_\epsilon(\tau^{(0)}\|\tau^{(1)})=\min\mathrm{Tr}\,\tau^{(1)}T$ over tests $0\le T\le1$ with $1-\mathrm{Tr}\,\tau^{(0)}T\le\epsilon$.
--   * **Definition 3**: $\beta^\Omega_\epsilon(\tau^{(0)}_{AB}\|\tau^{(1)}_{AB})=\inf\beta_\epsilon(\mathcal M\tau^{(0)}\|\mathcal M\tau^{(1)})$ over $\mathcal M\in\mathrm{mops}^\Omega(A{:}B\to A'{:}B')$ for arbitrary finite $A',B'$, the classical distributions being the diagonals of the outcome states; $D^\Omega_\epsilon=-\log\beta^\Omega_\epsilon$ (22). It is valued in the extended reals ($+\infty$ if $\Omega$ has no measurement operation).
--   * **Definitions 16-17**: $\beta^\Omega_\epsilon(\mathcal E,\rho_A)=\sup_{\sigma_B\in\mathrm{states}(B)}\beta^\Omega_\epsilon(\mathcal E_{B|A}\rho_{\tilde AA}\|\rho_{\tilde A}\sigma_B)$ with $\rho_{\tilde A}=\rho_A^T$, the bipartition being $\tilde A{:}B$; $I^\Omega_\epsilon(\mathcal E,\rho_A)=-\log\beta^\Omega_\epsilon(\mathcal E,\rho_A)$. For $\Omega=\mathbf{ALL}$ a real-valued version uses Definition 2.
--   * **(80)**: $\beta^*(T,\rho_{\tilde A})=\sup_{\sigma_B}\mathrm{Tr}\,T_{\tilde AB}(\rho_{\tilde A}\otimes\sigma_B)$.
--   * **Definition 27** ($\beta$ level): $\chi_\epsilon(\mathcal E,\rho_A)=-\log\inf\beta^{\mathbf{ALL}}_\epsilon\big(\mathcal E_{B|A}\eta_{CA}\,\|\,\eta_C\otimes\mathcal E(\rho_A)\big)$ over finite ensembles $\eta_{CA}=\sum_kp_k|k\rangle\langle k|_C\otimes\rho(k)_A$ with $\sum_kp_k\rho(k)_A=\rho_A$.
--   * The primal feasible set of (97)-(100) in the variables $(R_{\tilde AB},\lambda)$, the dual feasible set of (109)-(111) in $(F_{\tilde AB},G_B,\mu)$, and the dual objective $(1-\epsilon)\mu-\mathrm{Tr}\,F_{\tilde AB}(\rho_{\tilde A}\otimes1_B)$ (the reading of (108), see Proposition 26).
--
--   **Formalization Note** "min"/"max" are written as infima/suprema; for states and $\epsilon\ge0$ the feasible sets of Definitions 1-2 contain $T=1$ and the values lie in $[0,1]$. The arbitrary outcome systems of Definition 3 are $\mathrm{Fin}\,m\times\mathrm{Fin}\,k$; ensembles in Definition 27 have registers $C=\mathrm{Fin}\,n$. The platform's testing-relative-entropy definitions (e.g. `Bridge50.P01`'s `testingD`) are bundled in other papers' definition sets and do not cover restricted classes.
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Definitions 1-3 and Eq. (22), p. 3; Definitions 16-17, p. 5; Eq. (80), p. 8; Eqs. (96)-(100), (108)-(111), p. 9; Definition 27, p. 10

import Mathlib
import Definitions.hex_30.hex_64.Def_FBConverseQC_Classes

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace FBConverseQC

/-!
# Hypothesis testing quantities

Matthews, Wehner, arXiv:1210.4722v2: Definitions 1-3 and Eq. (22) (p. 3); Definitions 16-17
(p. 5); Eqs. (78)-(81) (p. 8); Eqs. (96)-(100) and (108)-(111) (p. 9); Definition 27 (p. 10).

* `betaClassical ϵ P0 P1` (Definition 1): `min Σ_r P1(r) T(r)` over tests `T : R → [0,1]` with
  type-I error `1 − Σ_r P0(r) T(r) ≤ ϵ`.
* `betaALL ϵ τ0 τ1` (Definition 2): `min Tr τ1 T` over POVM elements `0 ≤ T ≤ 1` with
  `1 − Tr τ0 T ≤ ϵ`.
* `betaOmega Ω ϵ τ0 τ1` (Definition 3): the infimum, over all finite outcome systems `A′, B′` and
  all measurement operations `M ∈ mops^Ω(A:B → A′:B′)`, of the classical `β_ϵ` of the outcome
  distributions `diag(M τ0)`, `diag(M τ1)`. It is valued in `EReal` so that an empty infimum
  (a class with no measurement operation) is `+∞`, as in the paper, and not the junk real `0`.
  `D^Ω_ϵ = −log β^Ω_ϵ` (22).
* `betaChanALL ϵ E ρ`, `betaChan Ω ϵ E ρ` (Definition 16):
  `β^Ω_ϵ(E, ρ_A) = max_{σ_B} β^Ω_ϵ(E_{B|A} ρ_{ÃA} ‖ ρ_Ã σ_B)` (as a supremum), with `ρ_Ã = ρᵀ`;
  `I^Ω_ϵ(E, ρ_A) = −log β^Ω_ϵ(E, ρ_A)` (Definition 17).
* `betaStar T ρ` (80): `max_{σ_B} Tr T (ρ_Ã ⊗ σ_B)` (as a supremum).
* `betaChi ϵ E ρ`: `χ_ϵ(E, ρ_A) = −log betaChi ϵ E ρ` (Definition 27), the infimum over finite
  ensembles of `ρ_A` of `β^ALL_ϵ(E_{B|A} η_{CA} ‖ η_C ⊗ E(ρ_A))`.
-/

variable {a b x y s : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y] [Fintype s] [DecidableEq s]

/-- Definition 1 (Eqs. (11)-(13)): `β_ϵ(P(0)‖P(1)) = min Σ_r P(1)(r) T(r)` subject to
`α = 1 − Σ_r P(0)(r) T(r) ≤ ϵ` and `0 ≤ T(r) ≤ 1` (written as an infimum; for probability vectors
and `ϵ ≥ 0` the feasible set contains `T = 1` and the infimum is attained). -/
def betaClassical (ϵ : ℝ) (P0 P1 : s → ℝ) : ℝ :=
  ⨅ T : {T : s → ℝ // (∀ r, 0 ≤ T r ∧ T r ≤ 1) ∧ 1 - ∑ r, P0 r * T r ≤ ϵ}, ∑ r, P1 r * T.1 r

/-- Definition 2 (Eqs. (15)-(17)): `β^ALL_ϵ(τ(0)‖τ(1)) = min Tr τ(1) T` subject to
`1 − Tr τ(0) T ≤ ϵ` and `0 ≤ T ≤ 1` (written as an infimum; for states and `ϵ ≥ 0` the feasible
set contains `T = 1`). -/
def betaALL (ϵ : ℝ) (τ0 τ1 : Matrix s s ℂ) : ℝ :=
  ⨅ T : {T : Matrix s s ℂ // IsTest T ∧ 1 - (τ0 * T).trace.re ≤ ϵ}, (τ1 * T.1).trace.re

/-- Definition 3 (Eqs. (19)-(21)): `β^Ω_ϵ(τ(0)_{AB}‖τ(1)_{AB}) = inf β_ϵ(M τ(0) ‖ M τ(1))` over
`M ∈ mops^Ω(A:B → A′:B′)` for arbitrary (finite) `A′ = Fin m`, `B′ = Fin k`; the classical
distributions are the diagonals of the outcome states. `EReal`-valued (`+∞` if no measurement
operation of `Ω` exists). -/
def betaOmega (Ω : OpClass) (ϵ : ℝ) (τ0 τ1 : Matrix (x × y) (x × y) ℂ) : EReal :=
  ⨅ (m : ℕ) (k : ℕ) (M : QMap (x × y) (Fin m × Fin k)) (_ : IsMop Ω M),
    ((betaClassical ϵ (fun o => (M τ0 o o).re) (fun o => (M τ1 o o).re) : ℝ) : EReal)

/-- Definition 16 for `Ω = ALL` (with Definition 2):
`β^ALL_ϵ(E, ρ_A) = sup_{σ_B ∈ states(B)} β^ALL_ϵ(E_{B|A} ρ_{ÃA} ‖ ρ_Ã ⊗ σ_B)`, `ρ_Ã = ρᵀ`.
The hypothesis `H0` state is `(id_Ã ⊗ E)(ρ_{ÃA})` on `ÃB` (`Ã` first). -/
def betaChanALL (ϵ : ℝ) (E : QMap a b) (ρ : Matrix a a ℂ) : ℝ :=
  ⨆ σ : {σ : Matrix b b ℂ // IsState σ}, betaALL ϵ (idTensor a E (purif ρ)) (ρᵀ ⊗ₖ σ.1)

/-- Definition 16 (with Definition 3): `β^Ω_ϵ(E, ρ_A) = sup_{σ_B} β^Ω_ϵ(E_{B|A} ρ_{ÃA} ‖ ρ_Ã ⊗ σ_B)`,
for the bipartition `Ã : B` (Alice holds `Ã`, Bob holds `B`). -/
def betaChan (Ω : OpClass) (ϵ : ℝ) (E : QMap a b) (ρ : Matrix a a ℂ) : EReal :=
  ⨆ σ : {σ : Matrix b b ℂ // IsState σ}, betaOmega Ω ϵ (idTensor a E (purif ρ)) (ρᵀ ⊗ₖ σ.1)

/-- Eq. (80): `β*(T, ρ_Ã) = max_{σ_B} Tr T_{ÃB} (ρ_Ã ⊗ σ_B)` (as a supremum over states). -/
def betaStar (T : Matrix (a × b) (a × b) ℂ) (ρ : Matrix a a ℂ) : ℝ :=
  ⨆ σ : {σ : Matrix b b ℂ // IsState σ}, (T * (ρᵀ ⊗ₖ σ.1)).trace.re

/-- Definition 27 at the `β` level: `χ_ϵ(E, ρ_A) = −log betaChi ϵ E ρ`, where `betaChi ϵ E ρ` is
the infimum, over finite ensembles `η_{CA} = Σ_k p_k |k⟩⟨k|_C ⊗ ρ(k)_A ∈ Ens(ρ_A)` (classical
register `C = Fin n`, `p` a probability vector, `ρ(k)` states, `Σ_k p_k ρ(k) = ρ_A`), of
`β^ALL_ϵ(E_{B|A} η_{CA} ‖ η_C ⊗ E(ρ_A))`. -/
def betaChi (ϵ : ℝ) (E : QMap a b) (ρ : Matrix a a ℂ) : ℝ :=
  sInf {v : ℝ | ∃ (n : ℕ) (p : Fin n → ℝ) (ρk : Fin n → Matrix a a ℂ),
    (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧ (∀ k, IsState (ρk k)) ∧ ∑ k, (p k : ℂ) • ρk k = ρ ∧
      v = betaALL ϵ (∑ k, (p k : ℂ) • (Matrix.single k k (1 : ℂ) ⊗ₖ E (ρk k)))
        (Matrix.diagonal (fun k => (p k : ℂ)) ⊗ₖ E ρ)}

/-- The feasible set of the primal SDP (Eqs. (97)-(100)), variables `(R_{ÃB}, λ)`:
`Tr_Ã R ≤ λ 1_B`, `Tr R (E_{B|A} Φ_{ÃA}) ≥ 1 − ϵ`, `R ≤ ρ_Ã ⊗ 1_B`, `R ≥ 0`, with the unnormalised
`Φ_{ÃA}` of Definition 12 and `ρ_Ã = ρᵀ`. -/
def sdpPrimalFeas (E : QMap a b) (ρ : Matrix a a ℂ) (ϵ : ℝ) :
    Set (Matrix (a × b) (a × b) ℂ × ℝ) :=
  {p | (p.2 • (1 : Matrix b b ℂ) - ptraceLeft a b p.1).PosSemidef ∧
    1 - ϵ ≤ (p.1 * idTensor a E (maxEnt a)).trace.re ∧
    (ρᵀ ⊗ₖ (1 : Matrix b b ℂ) - p.1).PosSemidef ∧ p.1.PosSemidef}

/-- The feasible set of the dual SDP (Eqs. (109)-(111)), variables `(F_{ÃB}, G_B, µ)`:
`1_Ã ⊗ G_B + F_{ÃB} ≥ µ E_{B|A} Φ_{ÃA}`, `Tr G_B ≤ 1`, `G_B, F_{ÃB}, µ ≥ 0`. -/
def sdpDualFeas (E : QMap a b) :
    Set (Matrix (a × b) (a × b) ℂ × Matrix b b ℂ × ℝ) :=
  {p | ((1 : Matrix a a ℂ) ⊗ₖ p.2.1 + p.1 - (p.2.2 : ℂ) • idTensor a E (maxEnt a)).PosSemidef ∧
    p.2.1.trace.re ≤ 1 ∧ p.2.1.PosSemidef ∧ p.1.PosSemidef ∧ 0 ≤ p.2.2}

/-- The dual objective (108), read as `(1 − ϵ)µ − Tr_{ÃB} F_{ÃB} (ρ_Ã ⊗ 1_B)`
(`= (1 − ϵ)µ − Tr F_Ã ρ_Ã` with `F_Ã := Tr_B F_{ÃB}`). -/
def sdpDualObj (ϵ : ℝ) (ρ : Matrix a a ℂ) (p : Matrix (a × b) (a × b) ℂ × Matrix b b ℂ × ℝ) : ℝ :=
  (1 - ϵ) * p.2.2 - (p.1 * (ρᵀ ⊗ₖ (1 : Matrix b b ℂ))).trace.re

end FBConverseQC


