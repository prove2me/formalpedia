-- Prove2me | Definitions.hex_df.hex_76.Def_AmortChanDiv_Channels
-- name    : AmortChanDiv_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:03.466941+00:00
-- url     : https://prove2.me/theorems/df76790b-337f-5e19-a2da-c2be1524efba
-- title:
--   Channel constructions: $\Phi_{RA}$, realized superchannels, joint covariance, classical-quantum, environment-parametrized/seizable and replacer channels
-- statement:
--   Channels $A\to B$ are linear maps on matrices (`MatrixMap a b ℂ`); quantum channels are CPTP (published `IsCPTP`). $I_R\otimes N$ acts on $R\times A$ (reference first).
--
--   * `maxEnt a` $=\Phi_{RA}=\frac1{|A|}\sum_{ij}|i\rangle\langle j|\otimes|i\rangle\langle j|$ with $R\cong A$ (1); `unnormMaxEnt a` $=\Gamma_{RA}=|A|\Phi_{RA}$.
--   * `superApply Λ Ω Ψ` $=\Omega_{BE\to D}\circ(\Psi_{A\to B}\otimes I_E)\circ\Lambda_{C\to AE}$, the physical realization (4) of a superchannel.
--   * `unitaryChannel U` $X\mapsto UXU^\dagger$; `twirl U X` $=\frac1{|G|}\sum_gU_gXU_g^\dagger$ (77). `IsJointlyCovariant N M U V`: $U_g$, $V_g$ unitary, $g\mapsto U_g(\cdot)U_g^\dagger$ a group action ($\mathcal U^{gh}=\mathcal U^g\circ\mathcal U^h$), and $N\circ\mathcal U^g=\mathcal V^g\circ N$, $M\circ\mathcal U^g=\mathcal V^g\circ M$ (76).
--   * `cqChannel ν` $\rho\mapsto\sum_x\langle x|\rho|x\rangle\nu^x$ (164)-(165); `kronAll ν` $=\bigotimes_x\nu^x$ on $B_1\cdots B_{|X|}$ (230)-(231).
--   * `envParam P θ` $\rho_A\mapsto P_{AE\to B}(\rho_A\otimes\theta_E)$ (239)-(240). `IsEnvSeizable P θN θM`: there are a finite reference $R$ (any dimension), a state $\rho_{RA}$ and a CPTP $D_{RB\to E}$ with $D(N(\rho_{RA}))=\theta^N$ and $D(M(\rho_{RA}))=\theta^M$ (Definition 36).
--   * `replacer τ` $X\mapsto\operatorname{Tr}[X]\tau_B$ (p. 43).
--
--   **Formalization Note.** Superchannels are used in their realized form (4); [28], quoted on p. 5, shows every superchannel has one. Joint covariance asks that $g\mapsto\mathcal U^g$ be an action of $G$ by unitary channels (a projective unitary representation), which is what "jointly covariant with respect to a group" means in (76) and what the twirl (77) needs.
-- source:
--   arXiv:1808.01498v2, (1), (3)-(4) p. 5; (76)-(77) pp. 16-17; (164)-(165) pp. 29-30; (230)-(231) p. 37; (239)-(240) p. 39; Definition 36 p. 41; p. 43

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Kronecker

noncomputable section

open Classical

/-!
# Channel constructions (Sections II.A, IV.C, VI, VII.B, VII.C)

Wilde–Berta–Hirche–Kaur, arXiv:1808.01498v2.

Systems are finite index types; channels `A → B` are linear maps `MatrixMap a b ℂ` (the published
`Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ`), quantum channels satisfy the published
`RegChannelRenyi.IsCPTP`; `RegChannelRenyi.idTensor r N = I_R ⊗ N` acts on `R × A` (reference
first); `RegChannelRenyi.ptraceLeft r s` traces out the left factor.

* `maxEnt a` is `Φ_RA` of (1) with `R = A` (`d = |A|`), `unnormMaxEnt a = |A| Φ_RA = Γ_RA`
  (p. 19).
* `superApply Λ Ω Ψ = Ω_{BE→D} ∘ (Ψ_{A→B} ⊗ I_E) ∘ Λ_{C→AE}` is the physical realization (4) of a
  superchannel (p. 5).
* `unitaryChannel U` is `X ↦ U X U†` (published `MatrixMap.conj`); `twirl U X = (1/|G|) Σ_g U_g X U_g†`
  (77); `IsJointlyCovariant` is (76) (p. 16).
* `cqChannel ν` is (164)-(165): `N(ρ) = Σ_x ⟨x|ρ|x⟩ ν^x`; `kronAll ν = ⊗_x ν^x` is (230)-(231),
  on the index type `X → B` (one copy `B_x` of `B` per letter).
* `envParam P θ` is (239)-(240): `ρ_A ↦ P_{AE→B}(ρ_A ⊗ θ_E)`; `IsEnvSeizable` is Definition 36
  (p. 41).
* `replacer τ` is `R(X) = Tr[X] τ` (p. 43).
-/

namespace AmortChanDiv

open RegChannelRenyi

variable {a b c d e : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]

/-- The maximally entangled state `Φ_RA = (1/|A|) Σ_{i,j} |i⟩⟨j|_R ⊗ |i⟩⟨j|_A` (1), with `R = A`
(reference first). -/
def maxEnt (a : Type) [Fintype a] [DecidableEq a] : Matrix (a × a) (a × a) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then (1 / (Fintype.card a : ℂ)) else 0

/-- The unnormalized maximally entangled operator `Γ_RA = |A| Φ_RA = Σ_{i,j} |i⟩⟨j| ⊗ |i⟩⟨j|`. -/
def unnormMaxEnt (a : Type) [Fintype a] [DecidableEq a] : Matrix (a × a) (a × a) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0

/-- Physical realization (4) of a superchannel:
`Θ[Ψ] = Ω_{BE→D} ∘ (Ψ_{A→B} ⊗ I_E) ∘ Λ_{C→AE}`. -/
def superApply (Λ : MatrixMap c (a × e) ℂ) (Ω : MatrixMap (b × e) d ℂ) (Ψ : MatrixMap a b ℂ) :
    MatrixMap c d ℂ :=
  Ω ∘ₗ (Ψ ⊗ₖₘ (LinearMap.id : MatrixMap e e ℂ)) ∘ₗ Λ

/-- The unitary channel `U(X) = U X U†`. -/
def unitaryChannel (U : Matrix a a ℂ) : MatrixMap a a ℂ :=
  MatrixMap.conj U

/-- The group twirl `(1/|G|) Σ_g U_g X U_g†` of (77). -/
def twirl {G : Type} [Fintype G] (U : G → Matrix a a ℂ) (X : Matrix a a ℂ) : Matrix a a ℂ :=
  (1 / (Fintype.card G : ℂ)) • ∑ g, U g * X * (U g)ᴴ

/-- Joint covariance (76) of `N` and `M` with respect to the finite group `G`: `g ↦ U_g` (on `A`)
and `g ↦ V_g` (on `B`) are unitaries, `g ↦ U_g(·)U_g†` is an action of `G` by unitary channels
(`U_{gh} = U_g ∘ U_h` as channels, i.e. a projective unitary representation), and
`N ∘ U_g = V_g ∘ N`, `M ∘ U_g = V_g ∘ M` for every `g`. -/
def IsJointlyCovariant {G : Type} [Group G] (N M : MatrixMap a b ℂ) (U : G → Matrix a a ℂ)
    (V : G → Matrix b b ℂ) : Prop :=
  (∀ g, U g ∈ Matrix.unitaryGroup a ℂ) ∧ (∀ g, V g ∈ Matrix.unitaryGroup b ℂ) ∧
  (∀ g h, unitaryChannel (U (g * h)) = unitaryChannel (U g) ∘ₗ unitaryChannel (U h)) ∧
  (∀ g, N ∘ₗ unitaryChannel (U g) = unitaryChannel (V g) ∘ₗ N) ∧
  (∀ g, M ∘ₗ unitaryChannel (U g) = unitaryChannel (V g) ∘ₗ M)

/-- The classical-quantum channel (164)-(165): `N_{X→B}(ρ) = Σ_x ⟨x|ρ|x⟩ ν^x_B`. -/
def cqChannel {x : Type} [Fintype x] [DecidableEq x] (ν : x → Matrix b b ℂ) : MatrixMap x b ℂ where
  toFun ρ := ∑ i, ρ i i • ν i
  map_add' ρ σ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' t ρ := by simp [Finset.smul_sum, smul_smul]

/-- The product state `ν^all_{B_1⋯B_{|X|}} = ⊗_x ν^x_{B_x}` (230)-(231), on the index type `X → B`
(component `x` is the system `B_x`). -/
def kronAll {x : Type} [Fintype x] [DecidableEq x] (ν : x → Matrix b b ℂ) :
    Matrix (x → b) (x → b) ℂ :=
  Matrix.of fun i j => ∏ y, ν y (i y) (j y)

/-- The linear map `ρ_A ↦ ρ_A ⊗ θ_E`. -/
def appendState (θ : Matrix e e ℂ) : MatrixMap a (a × e) ℂ where
  toFun ρ := ρ ⊗ₖ θ
  map_add' ρ σ := Matrix.add_kronecker ρ σ θ
  map_smul' t ρ := by simp [Matrix.smul_kronecker]

/-- Environment-parametrized channel (239)-(240): `N_{A→B}(ρ_A) = P_{AE→B}(ρ_A ⊗ θ_E)`. -/
def envParam (P : MatrixMap (a × e) b ℂ) (θ : Matrix e e ℂ) : MatrixMap a b ℂ :=
  P ∘ₗ appendState θ

/-- Definition 36: the environment-parametrized channels `envParam P θN`, `envParam P θM` are
environment seizable if there are a finite reference `R = ℂ^{k+1}` (any dimension), a state
`ρ_RA` and a channel `D_{RB→E}` with `D(N(ρ_RA)) = θ^N_E` (254) and `D(M(ρ_RA)) = θ^M_E` (255). -/
def IsEnvSeizable (P : MatrixMap (a × e) b ℂ) (θN θM : Matrix e e ℂ) : Prop :=
  ∃ (k : ℕ) (ρ : Matrix (Fin (k + 1) × a) (Fin (k + 1) × a) ℂ)
    (D : MatrixMap (Fin (k + 1) × b) e ℂ),
    IsDensity ρ ∧ IsCPTP D ∧
    D (idTensor (Fin (k + 1)) (envParam P θN) ρ) = θN ∧
    D (idTensor (Fin (k + 1)) (envParam P θM) ρ) = θM

/-- The replacer channel `R(X) = Tr[X] τ_B` (p. 43). -/
def replacer (τ : Matrix b b ℂ) : MatrixMap a b ℂ where
  toFun X := X.trace • τ
  map_add' X Y := by simp [Matrix.trace_add, add_smul]
  map_smul' t X := by simp [Matrix.trace_smul, smul_smul]

end AmortChanDiv


