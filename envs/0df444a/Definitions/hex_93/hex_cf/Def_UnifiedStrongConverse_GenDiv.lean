-- Prove2me | Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
-- name    : UnifiedStrongConverse_GenDiv
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:29:27.664917+00:00
-- url     : https://prove2.me/theorems/93cf5187-c1c3-50f8-b311-613d96edb788
-- title:
--   Generalized divergences, Properties 1-3, $d^{(c)}$, $d^{(q)}$ (5)-(6), $K^{(c)}$, $K^{(q)}$ (12)-(13) and the classical $K^{(c)}(X;Y)$ (26)
-- statement:
--   A **generalized divergence** $D$ assigns to every finite system $d$ a map $D_d(\rho\|\sigma)\in[-\infty,+\infty]$ on pairs of matrices (only positive semidefinite arguments matter).
--
--   * Property 1 (3): $D(\rho\|\sigma)\ge D(E(\rho)\|E(\sigma))$ for every CPTP map $E$ between any two finite systems and $\rho,\sigma\ge0$.
--   * Property 2 (4): $D(\rho\otimes\kappa\|\sigma\otimes\kappa)=D(\rho\|\sigma)$ for every state $\kappa$.
--   * $d^{(c)}(x\|\beta)=D(x\Pi_0+(1-x)\Pi_1\,\|\,\beta\Pi_0+(1-\beta)\Pi_1)$ (5) and $d^{(q)}(\alpha\|\beta)=D(\alpha\Pi_0+(1-\alpha)\Pi_1\,\|\,\beta\Pi_0+(1/\beta-\beta)\Pi_1)$ (6), evaluated in the standard basis of $\mathbb C^2$.
--   * Property 3: basis independence (for every two-dimensional system and orthonormal pair $\{\Pi_0,\Pi_1\}$ the value equals $d^{(c)}$, resp. $d^{(q)}$), and monotonicity: for $\beta\in[0,1]$, $\alpha\mapsto d^{(c)}(1-\alpha\|\beta)$ is decreasing on $0\le\alpha\le1-\beta$; for $\beta\in(0,1]$, $\alpha\mapsto d^{(q)}(\alpha\|\beta)$ is increasing on $\beta\le\alpha\le1$. Each half is a separate predicate; `Prop3c`/`Prop3q` is their conjunction.
--   * $K^{(c)}(A;B)_\rho=\inf_{\sigma_B}D(\rho_{AB}\|\rho_A\otimes\sigma_B)$ (12), $K^{(q)}(A;B)_\rho=\inf_{\sigma_B}D(\rho_{AB}\|1\otimes\sigma_B)$ (13), infima over density matrices $\sigma_B$; classical $K^{(c)}(X;Y)=\inf_{Q_Y}D(P_{XY}\|P_X\times Q_Y)$ (26), $D$ on diagonal matrices.
--   * The Rényi divergence of order $\lambda$ and the hockey-stick divergence as generalized divergences.
--
--   **Formalization Note.** "Decreasing"/"increasing" are read non-strictly. The properties are separate predicates because "it is not necessary that all these properties are satisfied" (p. 4); every result assumes those its proof uses.
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Sec. II, Properties 1-3, Eqs. (3)-(6), pp. 3-4; Eqs. (12)-(13), p. 4; Eq. (26), p. 5

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi
open scoped ComplexOrder Kronecker

noncomputable section

open Classical

namespace UnifiedStrongConverse

/-!
# Generalized divergences and the derived quantities `K^(c)`, `K^(q)`

Sharma–Warsi, arXiv:1205.1712v3, Sec. II, Properties 1-3 and Eqs. (5)-(6) (pp. 3-4),
Eqs. (12)-(13) (p. 4) and Eq. (26) (p. 5).

A generalized divergence is a family `D_d(ρ‖σ)` over every finite system `d`, with values in
`[−∞, +∞]` (`EReal`); only positive semidefinite arguments matter.  Each property is a separate
predicate because "it is not necessary that all these properties are satisfied" (p. 4): every
result assumes the ones its proof uses.

* Property 1 (3): monotonicity under every CPTP map between any two finite systems.
* Property 2 (4): `D(ρ ⊗ κ‖σ ⊗ κ) = D(ρ‖σ)` for every state `κ` of any finite system.
* Property 3: with `ρ = (1−α)Π₀ + αΠ₁`, `σ = βΠ₀ + (1−β)Π₁` (α, β ∈ [0,1]),
  `d^(c)(1−α‖β) := D(ρ‖σ)` (5) is independent of the orthonormal rank-one pair `{Π₀, Π₁}` and
  decreasing in `α` on `α ≤ 1 − β`; with `ρ = αΠ₀ + (1−α)Π₁`, `σ = βΠ₀ + (1/β − β)Π₁`
  (α ∈ [0,1], β ∈ (0,1]), `d^(q)(α‖β) := D(ρ‖σ)` (6) is independent of `{Π₀, Π₁}` and increasing
  in `α` on `α ≥ β`.  "Decreasing"/"increasing" are read non-strictly.  The basis-independence
  and the monotonicity halves are separate predicates; `dc`, `dq` are evaluated in the standard
  basis of `ℂ²` (`Fin 2`).
-/

/-- A generalized divergence: for every finite system `d`, a map `D_d : L(ℂ^d) × L(ℂ^d) → EReal`. -/
abbrev GenDiv : Type 1 :=
  ∀ (d : Type) [Fintype d] [DecidableEq d], Matrix d d ℂ → Matrix d d ℂ → EReal

/-- Property 1 (Eq. (3)): `D(ρ‖σ) ≥ D(E(ρ)‖E(σ))` for every CPTP map `E` and `ρ, σ ≥ 0`. -/
def Prop1 (D : GenDiv) : Prop :=
  ∀ (d d' : Type) [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (E : MatrixMap d d' ℂ), IsCPTP E → ∀ ρ σ : Matrix d d ℂ, ρ.PosSemidef → σ.PosSemidef →
      D d' (E ρ) (E σ) ≤ D d ρ σ

/-- Property 2 (Eq. (4)): `D(ρ ⊗ κ‖σ ⊗ κ) = D(ρ‖σ)` for every state `κ` and `ρ, σ ≥ 0`. -/
def Prop2 (D : GenDiv) : Prop :=
  ∀ (d e : Type) [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    (ρ σ : Matrix d d ℂ) (κ : Matrix e e ℂ), ρ.PosSemidef → σ.PosSemidef → IsDensity κ →
      D (d × e) (ρ ⊗ₖ κ) (σ ⊗ₖ κ) = D d ρ σ

/-- The diagonal qubit operator `x Π₀ + y Π₁` in the standard basis of `ℂ²`. -/
def diag2 (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(x : ℂ), (y : ℂ)]

/-- `d^(c)(x‖β) := D(xΠ₀ + (1−x)Π₁ ‖ βΠ₀ + (1−β)Π₁)` (Eq. (5) with `x = 1 − α`). -/
def dc (D : GenDiv) (x β : ℝ) : EReal :=
  D (Fin 2) (diag2 x (1 - x)) (diag2 β (1 - β))

/-- `d^(q)(α‖β) := D(αΠ₀ + (1−α)Π₁ ‖ βΠ₀ + (1/β − β)Π₁)` (Eq. (6)). -/
def dq (D : GenDiv) (α β : ℝ) : EReal :=
  D (Fin 2) (diag2 α (1 - α)) (diag2 β (1 / β - β))

/-- `x Π₀ + y Π₁` for an orthonormal pair `u₀, u₁` of a two-dimensional system. -/
def pairOp {d : Type} [Fintype d] [DecidableEq d] (u₀ u₁ : d → ℂ) (x y : ℝ) : Matrix d d ℂ :=
  (x : ℂ) • pureState u₀ + (y : ℂ) • pureState u₁

/-- An orthonormal pair `u₀, u₁` spanning a two-dimensional system (so `Π₀ + Π₁ = 1`). -/
def IsQubitBasis {d : Type} [Fintype d] [DecidableEq d] (u₀ u₁ : d → ℂ) : Prop :=
  Fintype.card d = 2 ∧ IsUnitVec u₀ ∧ IsUnitVec u₁ ∧ star u₀ ⬝ᵥ u₁ = 0

/-- Property 3, `d^(c)` part, basis independence: for every two-dimensional system and every
orthonormal pair, `D((1−α)Π₀ + αΠ₁‖βΠ₀ + (1−β)Π₁) = d^(c)(1−α‖β)`, `α, β ∈ [0,1]`. -/
def Prop3cBasis (D : GenDiv) : Prop :=
  ∀ (d : Type) [Fintype d] [DecidableEq d] (u₀ u₁ : d → ℂ), IsQubitBasis u₀ u₁ →
    ∀ α β : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → β ∈ Set.Icc (0 : ℝ) 1 →
      D d (pairOp u₀ u₁ (1 - α) α) (pairOp u₀ u₁ β (1 - β)) = dc D (1 - α) β

/-- Property 3, `d^(c)` part, monotonicity: for `β ∈ [0,1]`, `α ↦ d^(c)(1−α‖β)` is
(non-strictly) decreasing on `0 ≤ α ≤ 1 − β`. -/
def Prop3cMono (D : GenDiv) : Prop :=
  ∀ β : ℝ, β ∈ Set.Icc (0 : ℝ) 1 →
    AntitoneOn (fun α : ℝ => dc D (1 - α) β) (Set.Icc 0 (1 - β))

/-- Property 3 pertaining to `d^(c)`. -/
def Prop3c (D : GenDiv) : Prop :=
  Prop3cBasis D ∧ Prop3cMono D

/-- Property 3, `d^(q)` part, basis independence: for every two-dimensional system and every
orthonormal pair, `D(αΠ₀ + (1−α)Π₁‖βΠ₀ + (1/β − β)Π₁) = d^(q)(α‖β)`, `α ∈ [0,1]`, `β ∈ (0,1]`. -/
def Prop3qBasis (D : GenDiv) : Prop :=
  ∀ (d : Type) [Fintype d] [DecidableEq d] (u₀ u₁ : d → ℂ), IsQubitBasis u₀ u₁ →
    ∀ α β : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → β ∈ Set.Ioc (0 : ℝ) 1 →
      D d (pairOp u₀ u₁ α (1 - α)) (pairOp u₀ u₁ β (1 / β - β)) = dq D α β

/-- Property 3, `d^(q)` part, monotonicity: for `β ∈ (0,1]`, `α ↦ d^(q)(α‖β)` is
(non-strictly) increasing on `β ≤ α ≤ 1`. -/
def Prop3qMono (D : GenDiv) : Prop :=
  ∀ β : ℝ, β ∈ Set.Ioc (0 : ℝ) 1 → MonotoneOn (fun α : ℝ => dq D α β) (Set.Icc β 1)

/-- Property 3 pertaining to `d^(q)`. -/
def Prop3q (D : GenDiv) : Prop :=
  Prop3qBasis D ∧ Prop3qMono D

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- `K^(c)(A;B)_ρ := inf_{σ_B ∈ S(H_B)} D(ρ_AB‖ρ_A ⊗ σ_B)` (Eq. (12)), in `EReal`. -/
def Kc (D : GenDiv) (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  ⨅ (σ : Matrix b b ℂ) (_ : IsDensity σ), D (a × b) ρ (ptrB ρ ⊗ₖ σ)

/-- `K^(q)(A;B)_ρ := inf_{σ_B ∈ S(H_B)} D(ρ_AB‖1_A ⊗ σ_B)` (Eq. (13)), in `EReal`. -/
def Kq (D : GenDiv) (ρ : Matrix (a × b) (a × b) ℂ) : EReal :=
  ⨅ (σ : Matrix b b ℂ) (_ : IsDensity σ), D (a × b) ρ ((1 : Matrix a a ℂ) ⊗ₖ σ)

/-- Classical `K^(c)(X;Y) := inf_{Q_Y} D(P_XY‖P_X × Q_Y)` (Eq. (26)) for a joint distribution
`P_XY` on `X × Y`, with `D` evaluated on the commuting (diagonal) matrices. -/
def KcCl (D : GenDiv) (P : a → b → ℝ) : EReal :=
  ⨅ (Q : b → ℝ) (_ : IsProbVec Q),
    D (a × b) (Matrix.diagonal fun z => ((P z.1 z.2 : ℝ) : ℂ))
      (Matrix.diagonal fun z => (((∑ y, P z.1 y) * Q z.2 : ℝ) : ℂ))

/-- The Rényi divergence of order `λ` (Eq. (7)) as a generalized divergence. -/
def renyiDiv (l : ℝ) : GenDiv :=
  fun _ _ _ ρ σ => renyiPetz l ρ σ

/-- The hockey-stick divergence `Tr(ρ − γσ)⁺` (Eq. (9)) as a generalized divergence. -/
def hockeyDiv (γ : ℝ) : GenDiv :=
  fun _ _ _ ρ σ => ((hockeyStick γ ρ σ : ℝ) : EReal)

end UnifiedStrongConverse


