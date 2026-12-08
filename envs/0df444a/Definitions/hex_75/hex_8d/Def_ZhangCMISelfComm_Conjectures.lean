-- Prove2me | Definitions.hex_75.hex_8d.Def_ZhangCMISelfComm_Conjectures
-- name    : ZhangCMISelfComm_Conjectures
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:40.293615+00:00
-- url     : https://prove2.me/theorems/758dba5d-ec4f-583d-9bc6-5b8e90cb20b7
-- title:
--   The Section 3 inequalities as propositions: Kim's inequality and its mirror, (3.2), (3.3), and the modified monotonicity inequality
-- statement:
--   These are the paper's conjectured inequalities, recorded as propositions (they are never asserted in this mission; they appear only as hypotheses or as the two sides of an equivalence). $\|\cdot\|_1$ is the trace norm, entropies are in bits, and $M$ is the operator of Theorem 2.1.
--
--   - Kim's inequality for $\rho_{ABC}$ (p. 6): $I(A:C|B)_\rho\ge\frac{1}{2\ln2}\|\rho_{ABC}-MM^\dagger\|_1^2$; its mirror: $I(A:C|B)_\rho\ge\frac{1}{2\ln2}\|\rho_{ABC}-M^\dagger M\|_1^2$.
--   - `KimConjecture` / `KimConjectureAdj`: the respective inequality holds for every density matrix on every finite-dimensional $\mathcal H_A\otimes\mathcal H_B\otimes\mathcal H_C$.
--   - (3.2) for $\rho_{ABC}$: $I(A:C|B)_\rho\ge\frac{1}{2\ln2}\max\{\|\rho_{ABC}-MM^\dagger\|_1^2,\|\rho_{ABC}-M^\dagger M\|_1^2\}$.
--   - (3.3) for $\rho_{ABC}$: $I(A:C|B)_\rho\ge\frac{1}{8\ln2}\|[M,M^\dagger]\|_1^2$.
--   - **Modified monotonicity** (p. 7): for all finite-dimensional spaces $\mathcal H,\mathcal H'$, every quantum channel (CPTP linear map) $\Phi$ from operators on $\mathcal H$ to operators on $\mathcal H'$, and all states $\rho,\sigma$ on $\mathcal H$ with $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$:
--   $$S(\rho\|\sigma)\ge S(\Phi(\rho)\|\Phi(\sigma))+\tfrac{1}{2\ln2}\|\rho-\Phi^\dagger_\sigma\circ\Phi(\rho)\|_1^2 .$$
--
--   **Formalization Note** Universal statements quantify over finite index types in `Type` (every finite dimension). In modified monotonicity, the support inclusion makes both relative entropies finite (it passes to $\Phi(\rho),\Phi(\sigma)$); when it fails the paper's left side is $+\infty$ and the inequality is trivially true, so the restriction loses nothing. Channels may change the space ($\Phi=\operatorname{Tr}_C$ is the case the paper uses).
-- source:
--   L. Zhang, Conditional mutual information and self-commutator, arXiv:1212.5023v2, Section 3, pp. 6-7

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_15.hex_c5.Def_MomentPolytopes_QuantumFunctionals_RelativeEntropy
import Definitions.hex_69.hex_0f.Def_ZhangCMISelfComm_CMI
import Definitions.hex_fd.hex_8b.Def_ZhangCMISelfComm_OperatorM
import Definitions.hex_5d.hex_12.Def_ZhangCMISelfComm_selfCommutator
import Definitions.hex_53.hex_2d.Def_ZhangCMISelfComm_PetzMap

open scoped Matrix

noncomputable section

namespace ZhangCMISelfComm

/-!
# The conjectured inequalities of Section 3 (as propositions, never asserted)

L. Zhang, arXiv:1212.5023v2, Section 3, pp. 6-7. `‖·‖₁` is the published `WildeQIT.traceNorm`
(`Tr √(X† X)`), entropies are in bits, and `1/(2 ln 2)`, `1/(8 ln 2)` are the printed constants.
These are conjectures in the paper; they occur in this mission only as hypotheses.
-/

/-- Kim's inequality for one state (p. 6): `I(A:C|B)_ρ ≥ (1/(2 ln 2)) ‖ρ_ABC − MM†‖₁²`. -/
def KimIneq {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) : Prop :=
  cmi ρ ≥ 1 / (2 * Real.log 2) * WildeQIT.traceNorm (ρ - opM ρ * (opM ρ)ᴴ) ^ 2

/-- The mirrored inequality for one state (p. 6):
`I(A:C|B)_ρ ≥ (1/(2 ln 2)) ‖ρ_ABC − M†M‖₁²`. -/
def KimIneqAdj {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) : Prop :=
  cmi ρ ≥ 1 / (2 * Real.log 2) * WildeQIT.traceNorm (ρ - (opM ρ)ᴴ * opM ρ) ^ 2

/-- Kim's inequality holds for every tripartite state on every finite-dimensional
`H_A ⊗ H_B ⊗ H_C` (index types in `Type`). -/
def KimConjecture : Prop :=
  ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ), QAlgorithms.IsDensityMatrix ρ → KimIneq ρ

/-- The mirrored inequality holds for every tripartite state on every finite-dimensional
`H_A ⊗ H_B ⊗ H_C` (index types in `Type`). -/
def KimConjectureAdj : Prop :=
  ∀ (A B C : Type) [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ), QAlgorithms.IsDensityMatrix ρ → KimIneqAdj ρ

/-- Eq. (3.2) for one state (p. 6):
`I(A:C|B)_ρ ≥ (1/(2 ln 2)) max{‖ρ_ABC − MM†‖₁², ‖ρ_ABC − M†M‖₁²}`. -/
def Ineq32 {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) : Prop :=
  cmi ρ ≥ 1 / (2 * Real.log 2) *
    max (WildeQIT.traceNorm (ρ - opM ρ * (opM ρ)ᴴ) ^ 2)
      (WildeQIT.traceNorm (ρ - (opM ρ)ᴴ * opM ρ) ^ 2)

/-- Eq. (3.3) for one state (p. 6): `I(A:C|B)_ρ ≥ (1/(8 ln 2)) ‖[M, M†]‖₁²`. -/
def Ineq33 {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) : Prop :=
  cmi ρ ≥ 1 / (8 * Real.log 2) * WildeQIT.traceNorm (selfCommutator (opM ρ)) ^ 2

/-- The modified monotonicity inequality (p. 7), asserted for all finite-dimensional states
`ρ, σ` with `supp ρ ⊆ supp σ` and every quantum channel (CPTP linear map, published
`MomentPolytopes.QuantumFunctionals.IsCPTP`) `Φ` from `H` to `H'`:
`S(ρ‖σ) ≥ S(Φ(ρ)‖Φ(σ)) + (1/(2 ln 2)) ‖ρ − Φ†_σ ∘ Φ(ρ)‖₁²` (relative entropy in bits). -/
def ModifiedMonotonicity : Prop :=
  ∀ (m m' : Type) [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix m' m' ℂ) (ρ σ : Matrix m m ℂ),
    MomentPolytopes.QuantumFunctionals.IsCPTP Φ → QAlgorithms.IsDensityMatrix ρ →
      QAlgorithms.IsDensityMatrix σ → SuppLE ρ σ →
      relEntropy ρ σ ≥ relEntropy (Φ ρ) (Φ σ) +
        1 / (2 * Real.log 2) * WildeQIT.traceNorm (ρ - petzMap Φ σ (Φ ρ)) ^ 2

end ZhangCMISelfComm


