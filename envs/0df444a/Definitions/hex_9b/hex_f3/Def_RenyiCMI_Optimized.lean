-- Prove2me | Definitions.hex_9b.hex_f3.Def_RenyiCMI_Optimized
-- name    : RenyiCMI_Optimized
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:41:14.836267+00:00
-- url     : https://prove2.me/theorems/9bf38176-cb80-5aef-9553-bc4c2d1d6560
-- title:
--   Definitions 7 and 19, Proposition 2 templates, closed form (5.13), $\sigma^*$ (A.2), $I''_\alpha$, Rényi mutual informations, $I_{\max}$, $I_{\min}$, classical and pure states
-- statement:
--   Optimized quantities and auxiliary notions:
--
--   - Feasible sets: states $\tau_{AC},\theta_{BC},\omega_C$ obeying (4.3) relative to $\rho_{ABC}$, and states $\sigma_{ABC}$ with $\operatorname{supp}\rho_{ABC}\subseteq\operatorname{supp}\sigma_{ABC}$ (p. 9).
--   - The **fifteen templates** of Proposition 2, (4.7)-(4.14), for an objective $F(\tau_{AC},\theta_{BC},\omega_C)$ (fixed slots are marginals of $\rho$; $\tau_C,\theta_C,\sigma_{AC},\sigma_{BC},\sigma_C$ marginals of the optimized states), and the inf-sup templates with inf and sup interchanged. The **derived** Rényi (sandwiched) generalizations: $\Delta$ replaced by $\Delta_\alpha$ ($\tilde\Delta_\alpha$) in a given ordering (p. 14, p. 20).
--   - **Definition 7** (5.12): $I_\alpha(A;B|C)_\rho=\inf_{\sigma_{BC}}\Delta_\alpha(\rho_{ABC},\rho_{AC},\rho_C,\sigma_{BC})$ over states with $\operatorname{supp}\rho_{ABC}\subseteq\operatorname{supp}\sigma_{BC}$.
--   - **Definition 19** (6.13): $\tilde I_\alpha(A;B|C)_\rho=\inf_{\sigma_{BC}}\sup_{\omega_C}\tilde\Delta_\alpha(\rho_{ABC},\rho_{AC},\omega_C,\sigma_{BC})$, both over states obeying (4.3).
--   - The closed form (5.13)/(A.13) $\frac\alpha{\alpha-1}\log\operatorname{Tr}(\rho_C^{\frac{\alpha-1}2}\operatorname{Tr}_A\{\rho_{AC}^{\frac{1-\alpha}2}\rho_{ABC}^\alpha\rho_{AC}^{\frac{1-\alpha}2}\}\rho_C^{\frac{\alpha-1}2})^{1/\alpha}$ and the state $\sigma^*_{BC}$ of (A.2).
--   - (F.1)-(F.2) $I''_\alpha$, $\tilde I''_\alpha$: infima over $\sigma_{ABC}$ of $\Delta_\alpha(\rho,\sigma_{AC},\sigma_C,\sigma_{BC})$, $\tilde\Delta_\alpha(\cdot)$.
--   - Rényi mutual informations $I_\alpha(A;BC)_\rho=\inf_{\sigma_{BC}}D_\alpha(\rho_{ABC}\|\rho_A\otimes\sigma_{BC})$ (1.11), $I_\alpha(B;AC)_\rho$, and the sandwiched $\tilde I_\alpha(A;BC)_\rho$, $\tilde I_\alpha(B;AC)_\rho$ (F.34) via $\tilde D_\alpha$.
--   - (8.8)-(8.9) $I_\alpha(A;B|C)_{\rho|\rho}$, $\tilde I_\alpha(A;B|C)_{\rho|\rho}$; (6.56)-(6.57) $I_{\max}(A;B|C)_{\rho|\rho}=\Delta_{\max}(\rho,\rho_{AC},\rho_C,\rho_{BC})$, $I_{\min}=\tilde\Delta_{1/2}(\rho,\rho_{AC},\rho_C,\rho_{BC})$.
--   - Classical states $\rho_{ABC}=\sum p(a,b,c)|a\rangle\langle a|\otimes|b\rangle\langle b|\otimes|c\rangle\langle c|$ in some orthonormal bases (p. 29); pure four-party states $\psi_{ABCD}$ and the marginals $\psi_{ABC}$, $\psi_{ABD}$ (Section 7); product vectors, orthonormal families, Schmidt decompositions and the transpose with respect to a pair of bases (Lemma 31); the recovered state $\omega_{ABC}=\mathcal R_{C\to AC}(\rho_{BC})$ (8.27).
--
--   **Formalization Note** Every optimum is an `EReal` infimum/supremum over a subtype (an empty infimum is $+\infty$; a supremum may be $+\infty$). The feasible sets contain all states obeying (4.3), not only positive definite ones. $\psi_{ABD}$ is laid out as $B\times A\times D$ so that Definition 7 applied to it is $I_\alpha(B;A|D)_\psi$. $\tilde I_\alpha(A;BC)$ uses $\tilde D_\alpha$ with its $+\infty$ off-support rule.
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Sections 3-8 and Appendices A-F (see the module header)

import Mathlib
import Definitions.hex_3d.hex_33.Def_RenyiCMI_Basic
import Definitions.hex_dd.hex_4b.Def_RenyiCMI_Core

/-!
# Optimized quantities: Definitions 7 and 19, the Proposition 2 templates, and the rest

M. Berta, K. P. Seshadreesan, M. M. Wilde, arXiv:1403.6102v6:

* feasible sets: states obeying the support condition (4.3) relative to `ρ_ABC`, and states
  `σ_ABC` with `supp ρ_ABC ⊆ supp σ_ABC` (p. 9);
* the fifteen optimization templates of Proposition 2, Eqs. (4.7)-(4.14) (p. 9), with
  inf/sup interchanged for the four inf-sup templates; the "derived" Rényi generalizations
  (p. 14: "by using the different optimizations summarized in Proposition 2 and the different
  orderings");
* Definition 7, `I_α(A;B|C)_ρ` (5.12) (p. 14), and Definition 19, `Ĩ_α(A;B|C)_ρ` (6.13) (p. 20);
* the closed form (5.13)/(A.13) and the state `σ*_BC` of (A.2) (pp. 15, 36);
* `I''_α`, `Ĩ''_α` (F.1)-(F.2) (p. 46); Rényi mutual informations (1.11), (F.34) (pp. 3, 48);
* `I_α(A;B|C)_{ρ|ρ}`, `Ĩ_α(A;B|C)_{ρ|ρ}` (8.8)-(8.9), `I_max`, `I_min` (6.56)-(6.57);
* classical states (p. 29), pure four-party states and their marginals (Section 7), and the
  Schmidt-decomposition notions of Lemma 31 (p. 26).

All optimized quantities are `EReal`-valued infima/suprema over subtypes (an empty infimum is
`+∞`, a supremum may be `+∞`); no real `sInf`/`sSup` default value occurs.
-/

noncomputable section

namespace RenyiCMI

open Matrix Classical
open scoped Kronecker ComplexOrder

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

/-! ## Feasible sets -/

/-- States `τ_AC` with `supp ρ_ABC ⊆ supp(I_B ⊗ τ_AC)` (support condition (4.3)). -/
def FeasAC (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Type :=
  {τ : Matrix (A × C) (A × C) ℂ // WildeQIT.IsDensityOperator τ ∧ suppLE ρ (onAC B τ)}

/-- States `θ_BC` with `supp ρ_ABC ⊆ supp(I_A ⊗ θ_BC)` (support condition (4.3)). -/
def FeasBC (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Type :=
  {θ : Matrix (B × C) (B × C) ℂ // WildeQIT.IsDensityOperator θ ∧ suppLE ρ (onBC A θ)}

/-- States `ω_C` with `supp ρ_ABC ⊆ supp(I_AB ⊗ ω_C)` (support condition (4.3)). -/
def FeasC (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Type :=
  {ω : Matrix C C ℂ // WildeQIT.IsDensityOperator ω ∧ suppLE ρ (onC A B ω)}

/-- States `σ_ABC` with `supp ρ_ABC ⊆ supp σ_ABC`. -/
def FeasABC (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Type :=
  {σ : Matrix (A × B × C) (A × B × C) ℂ // WildeQIT.IsDensityOperator σ ∧ suppLE ρ σ}

/-- `τ_C = Tr_A τ_AC`. -/
def margCofAC (τ : Matrix (A × C) (A × C) ℂ) : Matrix C C ℂ :=
  WildeQIT.partialTraceLeft τ

/-- `θ_C = Tr_B θ_BC`. -/
def margCofBC (θ : Matrix (B × C) (B × C) ℂ) : Matrix C C ℂ :=
  WildeQIT.partialTraceLeft θ

/-! ## The fifteen optimization templates of Proposition 2 -/

/-- The fifteen right-hand sides of (4.7)-(4.14), in the order printed. -/
inductive Template
  /-- `Δ(ρ, ρ_AC, ρ_BC, ρ_C)` (first expression of (4.7)). -/
  | marg
  /-- `inf_τ Δ(ρ, τ_AC, ρ_BC, ρ_C)` (4.7). -/
  | infTau
  /-- `inf_θ Δ(ρ, ρ_AC, θ_BC, ρ_C)` (4.8). -/
  | infTheta
  /-- `sup_ω Δ(ρ, ρ_AC, ρ_BC, ω_C)` (4.8). -/
  | supOmega
  /-- `inf_τ Δ(ρ, τ_AC, ρ_BC, τ_C)` (4.9). -/
  | infTauTauC
  /-- `inf_τ sup_ω Δ(ρ, τ_AC, ρ_BC, ω_C)` (4.9). -/
  | infTauSupOmega
  /-- `inf_θ Δ(ρ, ρ_AC, θ_BC, θ_C)` (4.10). -/
  | infThetaThetaC
  /-- `inf_θ sup_ω Δ(ρ, ρ_AC, θ_BC, ω_C)` (4.10). -/
  | infThetaSupOmega
  /-- `inf_σ Δ(ρ, σ_AC, σ_BC, ρ_C)` (4.11). -/
  | infSigmaRhoC
  /-- `inf_{τ,θ} Δ(ρ, τ_AC, θ_BC, ρ_C)` (4.11). -/
  | infTauThetaRhoC
  /-- `inf_σ Δ(ρ, σ_AC, σ_BC, σ_C)` (4.12). -/
  | infSigma
  /-- `inf_{τ,θ} Δ(ρ, τ_AC, θ_BC, τ_C)` (4.12). -/
  | infTauThetaTauC
  /-- `inf_{τ,θ} Δ(ρ, τ_AC, θ_BC, θ_C)` (4.13). -/
  | infTauThetaThetaC
  /-- `inf_σ sup_ω Δ(ρ, σ_AC, σ_BC, ω_C)` (4.13). -/
  | infSigmaSupOmega
  /-- `inf_{τ,θ} sup_ω Δ(ρ, τ_AC, θ_BC, ω_C)` (4.14). -/
  | infTauThetaSupOmega
  deriving DecidableEq

/-- Evaluate a template for a state `ρ_ABC` and an objective `F τ_AC θ_BC ω_C` (the slots of
`Δ(ρ, τ, θ, ω)`): fixed slots are the marginals of `ρ`, `τ_C`/`θ_C`/`σ_*` are marginals of the
optimized state, and every optimization ranges over the feasible states of (4.3)
(`σ_ABC` with `supp ρ ⊆ supp σ`). -/
def templ (t : Template) (ρ : Matrix (A × B × C) (A × B × C) ℂ)
    (F : Matrix (A × C) (A × C) ℂ → Matrix (B × C) (B × C) ℂ → Matrix C C ℂ → EReal) :
    EReal :=
  match t with
  | .marg => F (margAC ρ) (margBC ρ) (margC ρ)
  | .infTau => ⨅ τ : FeasAC ρ, F τ.1 (margBC ρ) (margC ρ)
  | .infTheta => ⨅ θ : FeasBC ρ, F (margAC ρ) θ.1 (margC ρ)
  | .supOmega => ⨆ ω : FeasC ρ, F (margAC ρ) (margBC ρ) ω.1
  | .infTauTauC => ⨅ τ : FeasAC ρ, F τ.1 (margBC ρ) (margCofAC τ.1)
  | .infTauSupOmega => ⨅ τ : FeasAC ρ, ⨆ ω : FeasC ρ, F τ.1 (margBC ρ) ω.1
  | .infThetaThetaC => ⨅ θ : FeasBC ρ, F (margAC ρ) θ.1 (margCofBC θ.1)
  | .infThetaSupOmega => ⨅ θ : FeasBC ρ, ⨆ ω : FeasC ρ, F (margAC ρ) θ.1 ω.1
  | .infSigmaRhoC => ⨅ σ : FeasABC ρ, F (margAC σ.1) (margBC σ.1) (margC ρ)
  | .infTauThetaRhoC => ⨅ τ : FeasAC ρ, ⨅ θ : FeasBC ρ, F τ.1 θ.1 (margC ρ)
  | .infSigma => ⨅ σ : FeasABC ρ, F (margAC σ.1) (margBC σ.1) (margC σ.1)
  | .infTauThetaTauC => ⨅ τ : FeasAC ρ, ⨅ θ : FeasBC ρ, F τ.1 θ.1 (margCofAC τ.1)
  | .infTauThetaThetaC => ⨅ τ : FeasAC ρ, ⨅ θ : FeasBC ρ, F τ.1 θ.1 (margCofBC θ.1)
  | .infSigmaSupOmega => ⨅ σ : FeasABC ρ, ⨆ ω : FeasC ρ, F (margAC σ.1) (margBC σ.1) ω.1
  | .infTauThetaSupOmega => ⨅ τ : FeasAC ρ, ⨅ θ : FeasBC ρ, ⨆ ω : FeasC ρ, F τ.1 θ.1 ω.1

/-- The template with the infimum and supremum interchanged ("The infima and suprema can be
interchanged", p. 9): `sup_ω inf_…` for the four inf-sup templates (4.9), (4.10), (4.13), (4.14);
unchanged for the others. -/
def templSwap (t : Template) (ρ : Matrix (A × B × C) (A × B × C) ℂ)
    (F : Matrix (A × C) (A × C) ℂ → Matrix (B × C) (B × C) ℂ → Matrix C C ℂ → EReal) :
    EReal :=
  match t with
  | .infTauSupOmega => ⨆ ω : FeasC ρ, ⨅ τ : FeasAC ρ, F τ.1 (margBC ρ) ω.1
  | .infThetaSupOmega => ⨆ ω : FeasC ρ, ⨅ θ : FeasBC ρ, F (margAC ρ) θ.1 ω.1
  | .infSigmaSupOmega => ⨆ ω : FeasC ρ, ⨅ σ : FeasABC ρ, F (margAC σ.1) (margBC σ.1) ω.1
  | .infTauThetaSupOmega => ⨆ ω : FeasC ρ, ⨅ τ : FeasAC ρ, ⨅ θ : FeasBC ρ, F τ.1 θ.1 ω.1
  | t => templ t ρ F

/-- The Rényi generalization of the conditional mutual information derived from template `t`
and ordering `o` (p. 14): `Δ(ρ, τ, θ, ω)` replaced by `Δ_α(ρ, ·)` in ordering `o` with the same
states in the `τ`, `ω`, `θ` slots. -/
def derivedRenyi (o : Ordering) (t : Template) (ρ : Matrix (A × B × C) (A × B × C) ℂ)
    (α : ℝ) : EReal :=
  templ t ρ (fun τ θ ω => deltaα o ρ τ ω θ α)

/-- The sandwiched Rényi generalization derived from template `t` and ordering `o` (p. 20). -/
def derivedSandwiched (o : Ordering) (t : Template) (ρ : Matrix (A × B × C) (A × B × C) ℂ)
    (α : ℝ) : EReal :=
  templ t ρ (fun τ θ ω => deltaTα o ρ τ ω θ α)

/-! ## Definitions 7 and 19 -/

/-- **Definition 7** (5.12): the Rényi conditional mutual information
`I_α(A;B|C)_ρ = inf_{σ_BC} Δ_α(ρ_ABC, ρ_AC, ρ_C, σ_BC)` (ordering (5.3)), over all density
operators `σ_BC` with `supp ρ_ABC ⊆ supp(I_A ⊗ σ_BC)`; `α ∈ [0,1) ∪ (1,∞)`. -/
def renyiCMI (ρ : Matrix (A × B × C) (A × B × C) ℂ) (α : ℝ) : EReal :=
  ⨅ σ : FeasBC ρ, deltaα .tau_omega_theta ρ (margAC ρ) (margC ρ) σ.1 α

/-- **Definition 19** (6.13): the sandwiched Rényi conditional mutual information
`Ĩ_α(A;B|C)_ρ = inf_{σ_BC} sup_{ω_C} Δ̃_α(ρ_ABC, ρ_AC, ω_C, σ_BC)` (ordering (6.1)), both over
states obeying (4.3); `α ∈ (0,1) ∪ (1,∞)`. -/
def sandwichedRenyiCMI (ρ : Matrix (A × B × C) (A × B × C) ℂ) (α : ℝ) : EReal :=
  ⨅ σ : FeasBC ρ, ⨆ ω : FeasC ρ, deltaTα .tau_omega_theta ρ (margAC ρ) ω.1 σ.1 α

/-! ## Closed form and the optimizer -/

/-- The right-hand side of (5.13) = (A.13):
`α/(α−1) · log Tr (ρ_C^{(α−1)/2} Tr_A{ρ_AC^{(1−α)/2} ρ_ABC^α ρ_AC^{(1−α)/2}} ρ_C^{(α−1)/2})^{1/α}`
(implicit identities, generalized-inverse powers, `EReal`). -/
def closedForm (ρ : Matrix (A × B × C) (A × B × C) ℂ) (α : ℝ) : EReal :=
  (((α / (α - 1)) : ℝ) : EReal) *
    elog (gpow (idT B (gpow (margC ρ) ((α - 1) / 2)) *
        margBC (onAC B (gpow (margAC ρ) ((1 - α) / 2)) * gpow ρ α *
          onAC B (gpow (margAC ρ) ((1 - α) / 2))) *
        idT B (gpow (margC ρ) ((α - 1) / 2))) (1 / α)).trace.re

/-- `Tr_A{ρ_C^{(α−1)/2} ρ_AC^{(1−α)/2} ρ_ABC^α ρ_AC^{(1−α)/2} ρ_C^{(α−1)/2}}`, the operator in (A.2). -/
def sigmaStarCore (ρ : Matrix (A × B × C) (A × B × C) ℂ) (α : ℝ) : Matrix (B × C) (B × C) ℂ :=
  margBC (onC A B (gpow (margC ρ) ((α - 1) / 2)) * onAC B (gpow (margAC ρ) ((1 - α) / 2)) *
    gpow ρ α * onAC B (gpow (margAC ρ) ((1 - α) / 2)) * onC A B (gpow (margC ρ) ((α - 1) / 2)))

/-- The state `σ*_BC` of (A.2): `(sigmaStarCore)^{1/α} / Tr (sigmaStarCore)^{1/α}`. -/
def sigmaStar (ρ : Matrix (A × B × C) (A × B × C) ℂ) (α : ℝ) : Matrix (B × C) (B × C) ℂ :=
  (((gpow (sigmaStarCore ρ α) (1 / α)).trace.re)⁻¹ : ℂ) • gpow (sigmaStarCore ρ α) (1 / α)

/-! ## Appendix F and the Rényi mutual informations -/

/-- (F.1): `I''_α(A;B|C)_ρ = inf_{σ_ABC} Δ_α(ρ_ABC, σ_AC, σ_C, σ_BC)` over states `σ_ABC` with
`supp ρ ⊆ supp σ`. -/
def renyiCMIpp (ρ : Matrix (A × B × C) (A × B × C) ℂ) (α : ℝ) : EReal :=
  ⨅ σ : FeasABC ρ, deltaα .tau_omega_theta ρ (margAC σ.1) (margC σ.1) (margBC σ.1) α

/-- (F.2): `Ĩ''_α(A;B|C)_ρ = inf_{σ_ABC} Δ̃_α(ρ_ABC, σ_AC, σ_C, σ_BC)`. -/
def sandwichedRenyiCMIpp (ρ : Matrix (A × B × C) (A × B × C) ℂ) (α : ℝ) : EReal :=
  ⨅ σ : FeasABC ρ, deltaTα .tau_omega_theta ρ (margAC σ.1) (margC σ.1) (margBC σ.1) α

/-- `X_B ⊗ Y_AC` laid out on `A × B × C`. -/
def prodBAC (X : Matrix B B ℂ) (Y : Matrix (A × C) (A × C) ℂ) :
    Matrix (A × B × C) (A × B × C) ℂ :=
  Matrix.of fun x y => X x.2.1 y.2.1 * Y (x.1, x.2.2) (y.1, y.2.2)

/-- Rényi mutual information (1.11) with `BC` as second system:
`I_α(A;BC)_ρ = inf_{σ_BC} D_α(ρ_ABC ‖ ρ_A ⊗ σ_BC)` over all states `σ_BC`. -/
def mutualInfoA_BC (ρ : Matrix (A × B × C) (A × B × C) ℂ) (α : ℝ) : EReal :=
  ⨅ σ : {σ : Matrix (B × C) (B × C) ℂ // WildeQIT.IsDensityOperator σ},
    petzRenyi α ρ (margA ρ ⊗ₖ σ.1)

/-- `I_α(B;AC)_ρ = inf_{σ_AC} D_α(ρ_ABC ‖ ρ_B ⊗ σ_AC)` (1.11). -/
def mutualInfoB_AC (ρ : Matrix (A × B × C) (A × B × C) ℂ) (α : ℝ) : EReal :=
  ⨅ σ : {σ : Matrix (A × C) (A × C) ℂ // WildeQIT.IsDensityOperator σ},
    petzRenyi α ρ (prodBAC (margB ρ) σ.1)

/-- Sandwiched Rényi mutual information (F.34) with `BC` as second system:
`Ĩ_α(A;BC)_ρ = inf_{σ_BC} D̃_α(ρ_ABC ‖ ρ_A ⊗ σ_BC)`. -/
def sandMutualInfoA_BC (ρ : Matrix (A × B × C) (A × B × C) ℂ) (α : ℝ) : EReal :=
  ⨅ σ : {σ : Matrix (B × C) (B × C) ℂ // WildeQIT.IsDensityOperator σ},
    sandRenyi α ρ (margA ρ ⊗ₖ σ.1)

/-- `Ĩ_α(B;AC)_ρ = inf_{σ_AC} D̃_α(ρ_ABC ‖ ρ_B ⊗ σ_AC)` (F.34). -/
def sandMutualInfoB_AC (ρ : Matrix (A × B × C) (A × B × C) ℂ) (α : ℝ) : EReal :=
  ⨅ σ : {σ : Matrix (A × C) (A × C) ℂ // WildeQIT.IsDensityOperator σ},
    sandRenyi α ρ (prodBAC (margB ρ) σ.1)

/-! ## Section 6.3 and Section 8.3 quantities -/

/-- (8.8): `I_α(A;B|C)_{ρ|ρ} = Δ_α(ρ_ABC, ρ_AC, ρ_C, ρ_BC)` (ordering (5.3)). -/
def renyiCMIrho (ρ : Matrix (A × B × C) (A × B × C) ℂ) (α : ℝ) : EReal :=
  deltaα .tau_omega_theta ρ (margAC ρ) (margC ρ) (margBC ρ) α

/-- (8.9): `Ĩ_α(A;B|C)_{ρ|ρ} = Δ̃_α(ρ_ABC, ρ_AC, ρ_C, ρ_BC)` (ordering (6.1)). -/
def sandwichedRenyiCMIrho (ρ : Matrix (A × B × C) (A × B × C) ℂ) (α : ℝ) : EReal :=
  deltaTα .tau_omega_theta ρ (margAC ρ) (margC ρ) (margBC ρ) α

/-- (6.56): `I_max(A;B|C)_{ρ|ρ} = Δ_max(ρ_ABC, ρ_AC, ρ_C, ρ_BC)`. -/
def Imax (ρ : Matrix (A × B × C) (A × B × C) ℂ) : EReal :=
  deltaMax .tau_omega_theta ρ (margAC ρ) (margC ρ) (margBC ρ)

/-- (6.57) with (6.43): `I_min(A;B|C)_{ρ|ρ} = Δ_min(ρ_ABC, ρ_AC, ρ_C, ρ_BC) =
Δ̃_{1/2}(ρ_ABC, ρ_AC, ρ_C, ρ_BC)`. -/
def Imin (ρ : Matrix (A × B × C) (A × B × C) ℂ) : EReal :=
  deltaTα .tau_omega_theta ρ (margAC ρ) (margC ρ) (margBC ρ) (1 / 2)

/-- A classical tripartite state (p. 29): `ρ_ABC = Σ p(a,b,c) |a⟩⟨a| ⊗ |b⟩⟨b| ⊗ |c⟩⟨c|` for
orthonormal bases `{|a⟩}`, `{|b⟩}`, `{|c⟩}` of `H_A`, `H_B`, `H_C`, i.e. diagonal after a local
unitary change of basis `U_A ⊗ U_B ⊗ U_C`. -/
def IsClassical (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Prop :=
  ∃ UA ∈ Matrix.unitaryGroup A ℂ, ∃ UB ∈ Matrix.unitaryGroup B ℂ,
    ∃ UC ∈ Matrix.unitaryGroup C ℂ, ∃ p : A × B × C → ℝ,
      ρ = (UA ⊗ₖ (UB ⊗ₖ UC)) * Matrix.diagonal (fun x => (p x : ℂ)) * (UA ⊗ₖ (UB ⊗ₖ UC))ᴴ

/-! ## Pure states (Section 7) -/

/-- A unit vector: `⟨ψ|ψ⟩ = 1`. -/
def IsUnitVec {n : Type} [Fintype n] (ψ : n → ℂ) : Prop :=
  star ψ ⬝ᵥ ψ = 1

/-- The marginal `ψ_ABC = Tr_D |ψ⟩⟨ψ|` of a four-party vector on `A × B × C × D`. -/
def psiABC {D : Type} [Fintype D] (ψ : A × B × C × D → ℂ) : Matrix (A × B × C) (A × B × C) ℂ :=
  Matrix.of fun x y => ∑ d, ψ (x.1, x.2.1, x.2.2, d) * star (ψ (y.1, y.2.1, y.2.2, d))

/-- The marginal `ψ_ABD = Tr_C |ψ⟩⟨ψ|`, laid out as `B × A × D` (so that `B` occupies the first
slot, `A` the second and `D` the conditioning one, as in `I_α(B;A|D)_ψ`). -/
def psiBAD {D : Type} (ψ : A × B × C × D → ℂ) : Matrix (B × A × D) (B × A × D) ℂ :=
  Matrix.of fun x y => ∑ c, ψ (x.2.1, x.1, c, x.2.2) * star (ψ (y.2.1, y.1, c, y.2.2))

/-! ## Lemma 31 notions -/

/-- The product vector `|u⟩ ⊗ |v⟩` on `X × Y`. -/
def kronVec {X Y : Type} (u : X → ℂ) (v : Y → ℂ) : X × Y → ℂ :=
  fun p => u p.1 * v p.2

/-- An orthonormal family of vectors. -/
def IsOrthonormalFam {J X : Type} [Fintype X] (e : J → X → ℂ) : Prop :=
  ∀ j k, star (e j) ⬝ᵥ e k = if j = k then 1 else 0

/-- `|ψ⟩_AB = Σ_j s_j |e_j⟩_A |f_j⟩_B` is a Schmidt decomposition: orthonormal families `e`, `f`
and positive Schmidt coefficients `s`. -/
def IsSchmidtDecomp {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ} (ψ : X × Y → ℂ)
    (e : Fin n → X → ℂ) (f : Fin n → Y → ℂ) (s : Fin n → ℝ) : Prop :=
  IsOrthonormalFam e ∧ IsOrthonormalFam f ∧ (∀ j, 0 < s j) ∧
    ψ = ∑ j, ((s j : ℝ) : ℂ) • kronVec (e j) (f j)

/-- The transpose `M^T_B = Σ_{j,k} ⟨e_k|M|e_j⟩ |f_j⟩⟨f_k|` of an operator `M_A`, taken with respect
to the families `{|e_j⟩_A}`, `{|f_j⟩_B}` (which identify `|e_j⟩_A ↦ |f_j⟩_B`). -/
def transposeWrt {J X Y : Type} [Fintype J] [Fintype X] (e : J → X → ℂ) (f : J → Y → ℂ)
    (M : Matrix X X ℂ) : Matrix Y Y ℂ :=
  ∑ j, ∑ k, (star (e k) ⬝ᵥ (M *ᵥ e j)) • Matrix.vecMulVec (f j) (star (f k))

/-- `ψ_A = Tr_B |ψ⟩⟨ψ|` for a bipartite vector. -/
def pureMargL {X Y : Type} [Fintype Y] (ψ : X × Y → ℂ) : Matrix X X ℂ :=
  Matrix.of fun a a' => ∑ b, ψ (a, b) * star (ψ (a', b))

/-- `ψ_B = Tr_A |ψ⟩⟨ψ|` for a bipartite vector. -/
def pureMargR {X Y : Type} [Fintype X] (ψ : X × Y → ℂ) : Matrix Y Y ℂ :=
  Matrix.of fun b b' => ∑ a, ψ (a, b) * star (ψ (a, b'))

/-! ## Recovery (Proposition 35) -/

/-- `ω_ABC = R_{C→AC}(ρ_BC)` (8.27): the map `R : B(H_C) → B(H_AC)` applied to the `C` system of
`ρ_BC` (as `id_B ⊗ R`), with the output `B × (A × C)` regrouped as `A × B × C`. -/
def recoveredState (R : Matrix C C ℂ →ₗ[ℂ] Matrix (A × C) (A × C) ℂ)
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (A × B × C) (A × B × C) ℂ :=
  (chanSecond R (margBC ρ)).reindex (swapAB B A C) (swapAB B A C)

end RenyiCMI


