-- Prove2me | Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences
-- name    : AmortChanDiv_ChannelDivergences
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:48.227456+00:00
-- url     : https://prove2.me/theorems/cc239925-88ea-5856-a963-e8a7af983ee4
-- title:
--   Generalized divergences (45)-(49), channel divergence (Definition 2), amortized channel divergence (Definition 3) and their energy-constrained versions (117)-(118)
-- statement:
--   * A `DivFamily` $\mathbf D$ gives, for every finite system, a function of two operators with values in $[-\infty,+\infty]$. `IsGenDiv D` (generalized divergence, p. 12): on states the values are in $\mathbb R\cup\{+\infty\}$, and $\mathbf D(\rho\|\sigma)\ge\mathbf D(N(\rho)\|N(\sigma))$ for every quantum channel $N$ between any two finite systems (45). `IsFaithful`: $\mathbf D(\rho\|\rho)\le0$; `IsStronglyFaithful`: $\mathbf D(\rho\|\sigma)=0\iff\rho=\sigma$; `IsSubadditive`: (48); `HasDirectSum`: (49) with `cqState p ρ` $=\sum_xp(x)|x\rangle\langle x|\otimes\rho^x$.
--   * `relEntF`, `petzF α`, `sandF α`, `dmaxF`, `hilbertF α`, `cDistF`, `buresF` are the divergences of `AmortChanDiv.Divergences` as families.
--   * `chanD D N M` $=\sup_{R,\rho_{RA}}\mathbf D(N(\rho_{RA})\|M(\rho_{RA}))$ (51), over every finite reference dimension and every state.
--   * `amortD D N M` $=\sup_{R,\rho_{RA},\sigma_{RA}}[\mathbf D(N(\rho_{RA})\|M(\sigma_{RA}))-\mathbf D(\rho_{RA}\|\sigma_{RA})]$ (52), over every finite reference dimension and all pairs of (mixed) states.
--   * `chanDHE D H E N M` $=\sup\{\mathbf D(N(\psi_{RA})\|M(\psi_{RA})):\psi_{RA}$ pure, $R\cong A$, $\operatorname{Tr}[H\psi_A]\le E\}$ (117); `amortDHE D H E N M` is (52) restricted to $\operatorname{Tr}[H\rho_A]\le E$ and $\operatorname{Tr}[H\sigma_A]\le E$ (118). `marginalA` is $\operatorname{Tr}_R$, `energy H ρ` $=\operatorname{Tr}[H\rho]$.
--
--   **Formalization Note.** The reference system is $\mathbb C^{k+1}$ for every $k\in\mathbb N$. The difference in (52) and (118) is `EReal` subtraction with $\top-\top=\bot$, so a pair with $\mathbf D(\rho\|\sigma)=+\infty$ (where (52) is undefined) never raises the supremum. Suprema over empty sets (e.g. an energy bound below the ground energy) are $-\infty$.
-- source:
--   arXiv:1808.01498v2, Section IV.A p. 12; Definitions 2-3 p. 13; (117)-(118) pp. 21-22

import Mathlib
import Definitions.hex_27.hex_9f.Def_AmortChanDiv_Divergences
import Definitions.hex_df.hex_76.Def_AmortChanDiv_Channels

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Kronecker

noncomputable section

open Classical

/-!
# Generalized divergences, channel divergences and amortized channel divergences

Wilde–Berta–Hirche–Kaur, arXiv:1808.01498v2, Section IV.A (p. 12, (45)-(50)), Definition 2
(p. 13, (51)), Definition 3 (p. 13, (52)), and Section IV.F ((117)-(118), pp. 21-22).

* A `DivFamily` assigns to every finite system `d` a function `Matrix d d ℂ → Matrix d d ℂ → EReal`
  (only its values on states matter). `IsGenDiv D` is the paper's *generalized divergence* (p. 12):
  real or `+∞` on states (never `−∞`) and data processing (45) under every quantum channel between
  any two finite systems. `IsFaithful` (`D(ρ‖ρ) ≤ 0`), `IsStronglyFaithful`
  (`D(ρ‖σ) = 0 ↔ ρ = σ`), `IsSubadditive` (48) and `HasDirectSum` (49) are separate predicates.
* `relEntF`, `petzF α`, `sandF α`, `dmaxF`, `hilbertF α`, `cDistF`, `buresF` are the divergences of
  `AmortChanDiv.Divergences` as families.
* `chanD D N M` (51): supremum over the reference dimension (`R = ℂ^{k+1}`, every `k : ℕ`) and all
  (mixed) states `ρ_RA` of `D(N(ρ_RA)‖M(ρ_RA))`, where `N` acts as `I_R ⊗ N`.
* `amortD D N M` (52): supremum over `k` and all pairs of states `ρ_RA, σ_RA` of
  `D(N(ρ_RA)‖M(σ_RA)) − D(ρ_RA‖σ_RA)`, computed in `EReal` (`⊤ − ⊤ = ⊥`, so a pair with
  `D(ρ_RA‖σ_RA) = +∞` never raises the supremum).
* `chanDHE D H E N M` (117): supremum over pure `ψ_RA` with `R ≅ A` and `Tr[H_A ψ_A] ≤ E`;
  `amortDHE D H E N M` (118): supremum over `k` and pairs of states with `Tr[H_A ρ_A] ≤ E` and
  `Tr[H_A σ_A] ≤ E`. Suprema over empty sets are `⊥`.
-/

namespace AmortChanDiv

open RegChannelRenyi

/-- A divergence family: for every finite system `d`, a function of two operators on `d`. -/
def DivFamily : Type 1 :=
  ∀ (d : Type) [Fintype d] [DecidableEq d], Matrix d d ℂ → Matrix d d ℂ → EReal

/-- Data processing (45) under every quantum channel between any two finite systems. -/
def DataProcessing (D : DivFamily) : Prop :=
  ∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (N : MatrixMap a b ℂ), IsCPTP N → ∀ ρ σ : Matrix a a ℂ, IsDensity ρ → IsDensity σ →
      D b (N ρ) (N σ) ≤ D a ρ σ

/-- A generalized divergence (p. 12): values in `ℝ ∪ {+∞}` on states, and data processing (45). -/
def IsGenDiv (D : DivFamily) : Prop :=
  DataProcessing D ∧
  ∀ (d : Type) [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ),
    IsDensity ρ → IsDensity σ → D d ρ σ ≠ ⊥

/-- Faithful (p. 12): `D(ρ‖ρ) ≤ 0` for every state. -/
def IsFaithful (D : DivFamily) : Prop :=
  ∀ (d : Type) [Fintype d] [DecidableEq d] (ρ : Matrix d d ℂ), IsDensity ρ → D d ρ ρ ≤ 0

/-- Strongly faithful (p. 12): `D(ρ‖σ) = 0` iff `ρ = σ`, for states. -/
def IsStronglyFaithful (D : DivFamily) : Prop :=
  ∀ (d : Type) [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ),
    IsDensity ρ → IsDensity σ → (D d ρ σ = 0 ↔ ρ = σ)

/-- Sub-additivity with respect to tensor-product states (48):
`D(ρ_A ⊗ ω_B ‖ σ_A ⊗ τ_B) ≤ D(ρ_A‖σ_A) + D(ω_B‖τ_B)`. -/
def IsSubadditive (D : DivFamily) : Prop :=
  ∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ σ : Matrix a a ℂ) (ω τ : Matrix b b ℂ),
    IsDensity ρ → IsDensity σ → IsDensity ω → IsDensity τ →
      D (a × b) (ρ ⊗ₖ ω) (σ ⊗ₖ τ) ≤ D a ρ σ + D b ω τ

/-- The classical-quantum state `Σ_x p(x) |x⟩⟨x|_X ⊗ ρ^x` on `X × d`. -/
def cqState {x d : Type} [Fintype x] [DecidableEq x] [Fintype d] [DecidableEq d]
    (p : x → ℝ) (ρ : x → Matrix d d ℂ) : Matrix (x × d) (x × d) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 then (p i.1 : ℂ) * ρ i.1 i.2 j.2 else 0

/-- The direct-sum property (49) on classical-quantum states: for every finite alphabet `X`,
probability distribution `p_X` and families of states `ρ^x`, `σ^x`,
`D(Σ_x p(x)|x⟩⟨x| ⊗ ρ^x ‖ Σ_x p(x)|x⟩⟨x| ⊗ σ^x) = Σ_x p(x) D(ρ^x‖σ^x)`. -/
def HasDirectSum (D : DivFamily) : Prop :=
  ∀ (x d : Type) [Fintype x] [DecidableEq x] [Fintype d] [DecidableEq d]
    (p : x → ℝ) (ρ σ : x → Matrix d d ℂ),
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, IsDensity (ρ i)) → (∀ i, IsDensity (σ i)) →
      D (x × d) (cqState p ρ) (cqState p σ) = ∑ i, ((p i : ℝ) : EReal) * D d (ρ i) (σ i)

/-- Quantum relative entropy (5) as a family. -/
def relEntF : DivFamily := fun _ _ _ ρ σ => relEnt ρ σ

/-- Petz–Rényi divergence `D_α` (6)-(8) as a family. -/
def petzF (α : ℝ) : DivFamily := fun _ _ _ ρ σ => petz α ρ σ

/-- Sandwiched Rényi divergence `D̃_α` (11)-(12) as a family. -/
def sandF (α : ℝ) : DivFamily := fun _ _ _ ρ σ => sandwiched α ρ σ

/-- Max-relative entropy `D_max` (16) as a family. -/
def dmaxF : DivFamily := fun _ _ _ ρ σ => dmax ρ σ

/-- Hilbert α-divergence `H_α` (A1)-(A3) as a family. -/
def hilbertF (α : ℝ) : DivFamily := fun _ _ _ ρ σ => hilbertDiv α ρ σ

/-- c-distance (A15) as a family. -/
def cDistF : DivFamily := fun _ _ _ ρ σ => cDist ρ σ

/-- Bures distance (A15) as a family. -/
def buresF : DivFamily := fun _ _ _ ρ σ => bures ρ σ

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Generalized channel divergence, Definition 2 (51):
`D(N‖M) = sup_{R, ρ_RA} D(N_{A→B}(ρ_RA) ‖ M_{A→B}(ρ_RA))`, over every reference dimension
(`R = ℂ^{k+1}`) and every state `ρ_RA`. -/
def chanD (D : DivFamily) (N M : MatrixMap a b ℂ) : EReal :=
  ⨆ (k : ℕ) (ρ : Matrix (Fin (k + 1) × a) (Fin (k + 1) × a) ℂ) (_ : IsDensity ρ),
    D (Fin (k + 1) × b) (idTensor (Fin (k + 1)) N ρ) (idTensor (Fin (k + 1)) M ρ)

/-- Amortized channel divergence, Definition 3 (52):
`D^A(N‖M) = sup_{R, ρ_RA, σ_RA} [D(N(ρ_RA)‖M(σ_RA)) − D(ρ_RA‖σ_RA)]`, over every reference
dimension and all pairs of (mixed) states; `EReal` subtraction (`⊤ − ⊤ = ⊥`). -/
def amortD (D : DivFamily) (N M : MatrixMap a b ℂ) : EReal :=
  ⨆ (k : ℕ) (ρ : Matrix (Fin (k + 1) × a) (Fin (k + 1) × a) ℂ)
    (σ : Matrix (Fin (k + 1) × a) (Fin (k + 1) × a) ℂ)
    (_ : IsDensity ρ ∧ IsDensity σ),
    (D (Fin (k + 1) × b) (idTensor (Fin (k + 1)) N ρ) (idTensor (Fin (k + 1)) M σ) -
      D (Fin (k + 1) × a) ρ σ)

/-- The input marginal `ρ_A = Tr_R ρ_RA`. -/
def marginalA {r : Type} [Fintype r] [DecidableEq r] (ρ : Matrix (r × a) (r × a) ℂ) :
    Matrix a a ℂ :=
  ptraceLeft r a ρ

/-- The energy `Tr[H_A ρ_A]` (real part; real for Hermitian `H`, `ρ`). -/
def energy (H ρ : Matrix a a ℂ) : ℝ :=
  (H * ρ).trace.re

/-- Energy-constrained generalized channel divergence (117):
`D_{H,E}(N‖M) = sup_{ψ_RA : Tr[H_A ψ_A] ≤ E} D(N(ψ_RA)‖M(ψ_RA))`, over pure states `ψ_RA` with
`R ≅ A` (unit vectors on `A × A`, reference first). -/
def chanDHE (D : DivFamily) (H : Matrix a a ℂ) (E : ℝ) (N M : MatrixMap a b ℂ) : EReal :=
  ⨆ (ψ : a × a → ℂ) (_ : IsUnitVec ψ ∧ energy H (marginalA (pureState ψ)) ≤ E),
    D (a × b) (idTensor a N (pureState ψ)) (idTensor a M (pureState ψ))

/-- Amortized energy-constrained channel divergence (118): as `amortD`, restricted to pairs with
`Tr[H_A ρ_A] ≤ E` and `Tr[H_A σ_A] ≤ E`. -/
def amortDHE (D : DivFamily) (H : Matrix a a ℂ) (E : ℝ) (N M : MatrixMap a b ℂ) : EReal :=
  ⨆ (k : ℕ) (ρ : Matrix (Fin (k + 1) × a) (Fin (k + 1) × a) ℂ)
    (σ : Matrix (Fin (k + 1) × a) (Fin (k + 1) × a) ℂ)
    (_ : IsDensity ρ ∧ IsDensity σ ∧ energy H (marginalA ρ) ≤ E ∧ energy H (marginalA σ) ≤ E),
    (D (Fin (k + 1) × b) (idTensor (Fin (k + 1)) N ρ) (idTensor (Fin (k + 1)) M σ) -
      D (Fin (k + 1) × a) ρ σ)

end AmortChanDiv


