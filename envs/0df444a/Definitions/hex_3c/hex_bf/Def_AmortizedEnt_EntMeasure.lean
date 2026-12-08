-- Prove2me | Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure
-- name    : AmortizedEnt_EntMeasure
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:11.744254+00:00
-- url     : https://prove2.me/theorems/3cbf188d-c76d-5551-879a-63d681b3d1cb
-- title:
--   Entanglement measures, $E_R$, Rains relative entropy, amortized entanglement $E^A(\mathcal N)$, channel entanglement
-- statement:
--   An **entanglement measure** (p. 3) is a function $E$ of bipartite states that is monotone under LOCC channels ($E(C';D')_{\mathcal L(\rho)}\le E(C;D)_\rho$ for every LOCC channel $\mathcal L$ from $C:D$ to $C':D'$), equals zero on product states $\rho_C\otimes\rho_D$, and is non-negative. Properties: convex on states (2.15), zero on separable states, faithful (zero iff separable), additive (2.26), subadditive (2.27).
--
--   The **relative entropy of entanglement** is $E_R(C;D)_\tau=\inf_{\sigma\in\mathrm{SEP}(C:D)}D(\tau\|\sigma)$ (2.4) and the **Rains relative entropy** $R(C;D)_\tau=\inf_{\sigma\in\mathrm{PPT}'(C:D)}D(\tau\|\sigma)$ (2.6), $\mathrm{PPT}'(C:D)=\{\sigma\ge0:\|T_D\sigma\|_1\le1\}$ (2.7), with $D(\varsigma\|\xi)=\operatorname{Tr}\varsigma[\log_2\varsigma-\log_2\xi]$ if $\operatorname{supp}\varsigma\subseteq\operatorname{supp}\xi$ and $+\infty$ otherwise. $E_{PPT}$ is the infimum over PPT states (6.9).
--
--   The **amortized entanglement** (Definition 1) is
--   $$E^A(\mathcal N)=\sup_{\rho_{A'AB'}}E(A';BB')_{\theta}-E(A'A;B')_\rho,\qquad\theta_{A'BB'}=\mathcal N_{A\to B}(\rho_{A'AB'}),$$
--   the supremum over all finite dimensions of $A'$ and $B'$ and all states; $E^A_R$ and $R^A$ (Definitions 2–3) are the cases $E=E_R$, $E=R$. The **entanglement of a channel** is $E(\mathcal N)=\sup_{\psi_{A'A}}E(A';B)_{\mathcal N(\psi)}$ over pure $\psi$, $A'\cong A$ (2.8). A channel is **entanglement-breaking** if $(\mathrm{id}_R\otimes\mathcal N)(\rho_{RA})$ is separable for every reference $R$ and state $\rho_{RA}$.
--
--   **Formalization Note** Values are extended reals. An entanglement measure is required to take real (not $+\infty$) values on states: the paper treats $E$ as a real function whose values it subtracts in (2.1); without this, `EReal`'s $\top-\top=\bot$ would silently drop terms from the supremum. $E_R$ and $R$ are finite on states. LOCC is the published finite-round `IsLOCC`. $A'$, $B'$ range over `Fin a'`, `Fin b'` for every $a',b'$, which covers every finite dimension. Separable states are the published `IsSeparable`; the relative entropy is the published `qRelEntropy` (base 2, $+\infty$ off support).
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, pp. 3–9 (Section 2, Definitions 1–3, Eqs. (2.4), (2.6)–(2.8), (2.15), (2.26)–(2.27)), p. 22 (E_PPT)

import Mathlib
import Definitions.hex_79.hex_71.Def_AmortizedEnt_Basic
import Definitions.hex_1a.hex_22.Def_WildeQIT_IsSeparable
import Definitions.hex_ce.hex_a5.Def_WildeQIT_EntManip_IsLOCC
import Definitions.hex_83.hex_ad.Def_WildeQIT_EntManip_relEntEntanglement
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

namespace AmortizedEnt

/-!
# Entanglement measures, `E_R`, Rains relative entropy, amortized entanglement

Kaur–Wilde, arXiv:1707.07721v3, Section 2 (pp. 3–9), Definitions 1–3, Eqs. (2.8), (2.15),
(2.26)–(2.27).
-/

/-- A real function of bipartite operators on every pair of finite systems `C × D` (the cut
`C : D`), valued in `EReal` so that the published relative entropy of entanglement fits. -/
structure BipFun where
  /-- `E(C;D)_ρ` for an operator `ρ` on `C × D`. -/
  val : ∀ {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d],
    Matrix (c × d) (c × d) ℂ → EReal

/-- **Entanglement measure** (p. 3, following [HHHH09]): a function `E` of bipartite states that
(1) is monotone under LOCC channels: `E(C';D')_{L(ρ)} ≤ E(C;D)_ρ` for every LOCC channel
`L : C:D → C':D'` (published `WildeQIT.EntManip.IsLOCC`: finitely many compositions of one-way
rounds in either direction, arbitrary finite intermediate systems) and every state `ρ`;
(2) equals zero on product states `ρ_C ⊗ ρ_D`; (3) is non-negative; and (4) takes real values on
states ("a function of a bipartite quantum state"; the paper subtracts and compares its values). -/
def IsEntanglementMeasure (E : BipFun) : Prop :=
  (∀ {c d c' d' : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
      [Fintype c'] [DecidableEq c'] [Fintype d'] [DecidableEq d']
      (L : Matrix (c × d) (c × d) ℂ → Matrix (c' × d') (c' × d') ℂ),
      WildeQIT.EntManip.IsLOCC L → ∀ ρ, WildeQIT.IsDensityOperator ρ → E.val (L ρ) ≤ E.val ρ) ∧
  (∀ {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
      (ρC : Matrix c c ℂ) (ρD : Matrix d d ℂ), WildeQIT.IsDensityOperator ρC →
      WildeQIT.IsDensityOperator ρD → E.val (ρC ⊗ₖ ρD) = 0) ∧
  (∀ {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
      (ρ : Matrix (c × d) (c × d) ℂ), WildeQIT.IsDensityOperator ρ → 0 ≤ E.val ρ) ∧
  (∀ {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
      (ρ : Matrix (c × d) (c × d) ℂ), WildeQIT.IsDensityOperator ρ → E.val ρ ≠ ⊤)

/-- Convexity with respect to states (Eq. (2.15), p. 6):
`E(ρ^λ) ≤ λ E(ρ⁰) + (1 − λ) E(ρ¹)` for states `ρ⁰, ρ¹` and `λ ∈ [0, 1]`. -/
def IsConvexOnStates (E : BipFun) : Prop :=
  ∀ {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (ρ₀ ρ₁ : Matrix (c × d) (c × d) ℂ) (l : ℝ), WildeQIT.IsDensityOperator ρ₀ →
    WildeQIT.IsDensityOperator ρ₁ → 0 ≤ l → l ≤ 1 →
    E.val ((l : ℂ) • ρ₀ + ((1 - l : ℝ) : ℂ) • ρ₁) ≤
      (l : EReal) * E.val ρ₀ + ((1 - l : ℝ) : EReal) * E.val ρ₁

/-- `E` vanishes on every separable state (Proposition 5, p. 6); `SEP` is the published
`WildeQIT.IsSeparable` (convex combinations of product pure states). -/
def IsZeroOnSeparable (E : BipFun) : Prop :=
  ∀ {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (σ : Matrix (c × d) (c × d) ℂ), WildeQIT.IsSeparable σ → E.val σ = 0

/-- Faithfulness (p. 6): on states, `E(ρ) = 0` if and only if `ρ` is separable. -/
def IsFaithful (E : BipFun) : Prop :=
  ∀ {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (ρ : Matrix (c × d) (c × d) ℂ), WildeQIT.IsDensityOperator ρ →
    (E.val ρ = 0 ↔ WildeQIT.IsSeparable ρ)

/-- Additivity with respect to states (Eq. (2.26), p. 8):
`E(C₁C₂; D₁D₂)_{ξ⊗ζ} = E(C₁;D₁)_ξ + E(C₂;D₂)_ζ` for states `ξ, ζ`. -/
def IsAdditive (E : BipFun) : Prop :=
  ∀ {c₁ d₁ c₂ d₂ : Type} [Fintype c₁] [DecidableEq c₁] [Fintype d₁] [DecidableEq d₁]
    [Fintype c₂] [DecidableEq c₂] [Fintype d₂] [DecidableEq d₂]
    (ξ : Matrix (c₁ × d₁) (c₁ × d₁) ℂ) (ζ : Matrix (c₂ × d₂) (c₂ × d₂) ℂ),
    WildeQIT.IsDensityOperator ξ → WildeQIT.IsDensityOperator ζ →
    E.val (bipTensor ξ ζ) = E.val ξ + E.val ζ

/-- Subadditivity with respect to states (Eq. (2.27), p. 8):
`E(C₁C₂; D₁D₂)_{ξ⊗ζ} ≤ E(C₁;D₁)_ξ + E(C₂;D₂)_ζ` for states `ξ, ζ`. -/
def IsSubadditive (E : BipFun) : Prop :=
  ∀ {c₁ d₁ c₂ d₂ : Type} [Fintype c₁] [DecidableEq c₁] [Fintype d₁] [DecidableEq d₁]
    [Fintype c₂] [DecidableEq c₂] [Fintype d₂] [DecidableEq d₂]
    (ξ : Matrix (c₁ × d₁) (c₁ × d₁) ℂ) (ζ : Matrix (c₂ × d₂) (c₂ × d₂) ℂ),
    WildeQIT.IsDensityOperator ξ → WildeQIT.IsDensityOperator ζ →
    E.val (bipTensor ξ ζ) ≤ E.val ξ + E.val ζ

/-- **Relative entropy of entanglement** `E_R(C;D)_τ = inf_{σ ∈ SEP(C:D)} D(τ‖σ)` (Eq. (2.4),
p. 4): the published `WildeQIT.EntManip.relEntEntanglement` (infimum in `EReal` of the published
`WildeQIT.QMemory.qRelEntropy` — base 2, `+∞` unless `supp τ ⊆ supp σ` — over separable states). -/
def relEntEnt : BipFun :=
  ⟨fun ρ => WildeQIT.EntManip.relEntEntanglement ρ⟩

/-- The Rains set `PPT'(C:D) = {σ_{CD} : σ ≥ 0 ∧ ‖T_D(σ)‖₁ ≤ 1}` (Eq. (2.7), p. 4); its elements
need not have unit trace. -/
def IsRainsSet {c d : Type} [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (σ : Matrix (c × d) (c × d) ℂ) : Prop :=
  σ.PosSemidef ∧ WildeQIT.traceNorm (partialTransposeRight σ) ≤ 1

/-- **Rains relative entropy** `R(C;D)_τ = inf_{σ ∈ PPT'(C:D)} D(τ‖σ)` (Eq. (2.6), p. 4), an
infimum in `EReal` of the same relative entropy as `relEntEnt`. -/
def rains : BipFun :=
  ⟨fun {c d} _ _ _ _ ρ =>
    ⨅ σ : {σ : Matrix (c × d) (c × d) ℂ // IsRainsSet σ}, WildeQIT.QMemory.qRelEntropy ρ σ.1⟩

/-- Relative entropy to PPT states, `E_PPT(C;D)_τ = inf D(τ‖σ)` over states `σ` with
`T_D(σ) ≥ 0` (Eq. (6.9), p. 22). -/
def relEntPPT : BipFun :=
  ⟨fun {c d} _ _ _ _ ρ =>
    ⨅ σ : {σ : Matrix (c × d) (c × d) ℂ //
        WildeQIT.IsDensityOperator σ ∧ (partialTransposeRight σ).PosSemidef},
      WildeQIT.QMemory.qRelEntropy ρ σ.1⟩

/-- **Amortized entanglement** (Definition 1, Eq. (2.1), p. 4):
`E^A(N) ≡ sup_{ρ_{A'AB'}} E(A';BB')_θ − E(A'A;B')_ρ`, `θ_{A'BB'} ≡ N_{A→B}(ρ_{A'AB'})`.
The supremum ranges over every finite dimension of `A'` and `B'` (`Fin a'`, `Fin b'`, no cap) and
every state `ρ` on `(A' × A) × B'`; the input cut is `A'A : B'`, the output cut `A' : BB'`. -/
def amortized (E : BipFun) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (N : WildeQIT.QChannel A B) : EReal :=
  ⨆ (a' : ℕ) (b' : ℕ)
    (ρ : {ρ : Matrix ((Fin a' × A) × Fin b') ((Fin a' × A) × Fin b') ℂ //
      WildeQIT.IsDensityOperator ρ}),
    E.val (amortOut N ρ.1) - E.val ρ.1

/-- Amortized relative entropy of entanglement `E^A_R(N)` (Definition 2, Eq. (2.3), p. 4). -/
def amortizedREE {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : WildeQIT.QChannel A B) : EReal :=
  amortized relEntEnt N

/-- Amortized Rains relative entropy `R^A(N)` (Definition 3, Eq. (2.5), p. 4). -/
def amortizedRains {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : WildeQIT.QChannel A B) : EReal :=
  amortized rains N

/-- Entanglement of a channel (Eqs. (2.8)–(2.9), p. 5): `E(N) ≡ sup_{ψ_{A'A}} E(A';B)_θ`,
`θ_{A'B} ≡ N_{A→B}(ψ_{A'A})`, over pure states `ψ` with `A'` isomorphic to `A` (here `A' = A`, the
first factor). -/
def channelEnt (E : BipFun) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (N : WildeQIT.QChannel A B) : EReal :=
  ⨆ ψ : {ψ : A × A → ℂ // ∑ i, ‖ψ i‖ ^ 2 = 1},
    E.val (applyRight (r := A) N (vecMulVec ψ.1 (star ψ.1)))

/-- Entanglement-breaking channel (p. 6, [HSR03]): for every finite reference `R` and every input
state `ρ_{RA}`, the output `(id_R ⊗ N)(ρ_{RA})` is separable. -/
def IsEntanglementBreaking {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (N : WildeQIT.QChannel A B) : Prop :=
  ∀ (r : ℕ) (ρ : Matrix (Fin r × A) (Fin r × A) ℂ), WildeQIT.IsDensityOperator ρ →
    WildeQIT.IsSeparable (applyRight N ρ)

end AmortizedEnt


