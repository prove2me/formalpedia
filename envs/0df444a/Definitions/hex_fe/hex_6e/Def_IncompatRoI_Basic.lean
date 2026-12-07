-- Prove2me | Definitions.hex_fe.hex_6e.Def_IncompatRoI_Basic
-- name    : IncompatRoI_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:41.423947+00:00
-- url     : https://prove2.me/theorems/fe6ee867-778b-5bb6-95e7-0624cb682fcf
-- title:
--   Quantum channels, diamond norm, POVMs, measurement channels, instruments, compatibility (Definition 1) and Choi operators
-- statement:
--   A finite-dimensional quantum system is a finite set $A$ indexing the standard basis of $\mathcal H_A=\mathbb C^A$; operators on $\mathcal H_A$ are $A\times A$ complex matrices, and the composite system $B_1\cdots B_n$ has the product basis $\prod_i B_i$.
--
--   1. A **quantum channel** $\Phi\in\mathcal C(A\to B)$ is a linear map $L(\mathcal H_A)\to L(\mathcal H_B)$ that is completely positive ($\Phi\otimes\mathrm{id}_k$ maps positive semidefinite operators on $\mathcal H_A\otimes\mathbb C^k$ to positive semidefinite operators, for every $k$) and trace preserving.
--   2. The **diamond norm** of a linear map is
--   $$\|\Phi\|_\diamond=\sup_{k\in\mathbb N}\ \sup_{\rho\in S(\mathcal H_A\otimes\mathbb C^k)}\|(\Phi\otimes\mathrm{id}_k)(\rho)\|_1,$$
--   with the full trace norm $\|\cdot\|_1$ (not halved); the diamond-norm distance of channels is $\|\Lambda-\Xi\|_\diamond$.
--   3. The **operator norm** $\|M\|$ is the largest singular value.
--   4. A **POVM** $E^X=\{E^x\}_{x\in X}$ ($X$ finite) satisfies $E^x\succeq0$ and $\sum_xE^x=1_A$; it is **trivial** if every $E^x$ is a multiple of $1_A$. Its **measurement channel** is $\Gamma^E(\rho)=\sum_x\mathrm{Tr}[E^x\rho]\,|x\rangle\langle x|_X$.
--   5. A channel–POVM pair $(\Lambda_{A\to B},E^X)$ is **compatible** ($\Lambda$ is an $E$-channel) if there is a CP-instrument $\{\mathcal I^x\}$ with $\sum_x\mathcal I^x=\Lambda$ and $\mathcal I^{x\dagger}(1_B)=E^x$. Two POVMs are **jointly measurable** if a POVM $G^{XY}$ has marginals $\sum_yG^{xy}=E^x$, $\sum_xG^{xy}=F^y$.
--   6. **Definition 1.** Channels $\Lambda^{(i)}_{A\to B_i}$, $i=1,\dots,n$, are **compatible** if some channel $\Theta_{A\to B_1\cdots B_n}$ satisfies $\mathrm{Tr}_{B_{j\ne i}}\circ\Theta=\Lambda^{(i)}$ for every $i$.
--   7. The **Choi operator** of $\Psi_{A\to B}$ is $C_{BR}(\Psi)=(\Psi\otimes\mathrm{id}_R)(|\phi\rangle\langle\phi|_{AR})$, $R\simeq A$, with the unnormalized $|\phi\rangle=\sum_i|i\rangle_A|i\rangle_R$ in the standard basis.
--
--   These are the objects of Sections 2–3 and Appendix B of the paper, shared by every statement of the mission.
--
--   **Formalization Note** Linear maps are `Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ`; $\Phi\otimes\mathrm{id}_R$ acts block-wise on `Matrix (A × R) (A × R) ℂ` (system first). The diamond norm is the real `sSup` of a set that is bounded for every linear map. The adjoint condition $\mathcal I^{x\dagger}(1_B)=E^x$ is stated in the equivalent form $\mathrm{Tr}\,\mathcal I^x(\rho)=\mathrm{Tr}[E^x\rho]$ for all $\rho$. The trace norm is the platform definition `WildeQIT.traceNorm` ($\mathrm{Tr}\sqrt{M^\dagger M}$). A pair $(\Lambda,\Xi)$ is the `Fin 2`-indexed family `pairFam Λ Ξ`.
-- source:
--   arXiv:2605.11924v3, Section 2 (pp. 2-3), Definition 1 (p. 3), channel-POVM and POVM compatibility (pp. 3-4), Appendix B (Choi operator, pp. 21-22)

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-! # Quantum channels, diamond norm, compatibility (arXiv:2605.11924v3, Sections 2-3, pp. 2-4)

A finite-dimensional quantum system is a finite type `A` (the standard basis of `H_A = ℂ^A`);
operators on `H_A` are `Matrix A A ℂ`. A linear map `L(H_A) → L(H_B)` is a `ℂ`-linear map
`Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ`. The composite system `B_1 ⋯ B_n` of a `Fin n`-indexed family
of systems is the product type `(i : Fin n) → B i` (tensor product of the standard bases); the
system `A ⊗ R` is `A × R`. -/

section Channels

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- `Φ ⊗ id_R` (p. 3): the map `Φ` applied block-wise to an operator on `H_A ⊗ H_R`, the system
`A` first and the reference `R` second. -/
def ampliate (R : Type) (Φ : Matrix A A ℂ → Matrix B B ℂ) (X : Matrix (A × R) (A × R) ℂ) :
    Matrix (B × R) (B × R) ℂ :=
  Matrix.of fun p q => Φ (Matrix.of fun a a' => X (a, p.2) (a', q.2)) p.1 q.1

/-- Complete positivity: `Φ ⊗ id_k` maps positive semidefinite operators on `H_A ⊗ ℂ^k` to positive
semidefinite operators, for every `k ∈ ℕ`. -/
def IsCP (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ (k : ℕ) (X : Matrix (A × Fin k) (A × Fin k) ℂ), X.PosSemidef →
    (ampliate (Fin k) Φ X).PosSemidef

/-- Trace preservation: `Tr Φ(X) = Tr X` for every operator `X`. -/
def IsTP (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  ∀ X : Matrix A A ℂ, (Φ X).trace = X.trace

/-- A quantum channel (p. 3): a completely positive trace-preserving linear map; the set
`C(A → B)`. -/
def IsChannel (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop := IsCP Φ ∧ IsTP Φ

/-- A density operator (state): positive semidefinite with unit trace; the set `S(H)`. -/
def IsState {S : Type} [Fintype S] (ρ : Matrix S S ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- The diamond norm of a linear map (p. 3), with the full (not halved) trace norm:
`‖Φ‖⋄ = sup_{k ∈ ℕ} sup_{ρ ∈ S(H_A ⊗ ℂ^k)} ‖(Φ ⊗ id_k)(ρ)‖₁`.
The diamond-norm distance of channels is `diamondNorm (Λ - Ξ)`, since
`(Λ ⊗ id_k)(ρ) - (Ξ ⊗ id_k)(ρ) = ((Λ - Ξ) ⊗ id_k)(ρ)`. The set is bounded for every linear map
between finite-dimensional spaces, and empty only when `A` is empty (then `Φ = 0`). -/
noncomputable def diamondNorm (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : ℝ :=
  sSup {t : ℝ | ∃ (k : ℕ) (ρ : Matrix (A × Fin k) (A × Fin k) ℂ), IsState ρ ∧
    t = WildeQIT.traceNorm (ampliate (Fin k) Φ ρ)}

end Channels

/-- The operator norm `‖M‖` (largest singular value) of a square matrix, i.e. the norm of `M` as
an operator on the Euclidean space `ℂ^m`. -/
noncomputable def opNorm {m : Type} [Fintype m] [DecidableEq m] (M : Matrix m m ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m) M‖

section POVM

variable {A : Type} [Fintype A] [DecidableEq A]

/-- A POVM `E^X = {E^x}_{x ∈ X}` on `A` (p. 3) with finite outcome set `X`: `E^x ⪰ 0` and
`Σ_x E^x = 1_A`; the set `M(A)`. -/
def IsPOVM {X : Type} [Fintype X] (E : X → Matrix A A ℂ) : Prop :=
  (∀ x, (E x).PosSemidef) ∧ ∑ x, E x = 1

/-- A POVM is uninformative (trivial) (p. 3) if every element is a multiple of the identity:
`E^x = p_x 1_A`. -/
def IsTrivialPOVM {X : Type} (E : X → Matrix A A ℂ) : Prop :=
  ∀ x, ∃ p : ℂ, E x = p • (1 : Matrix A A ℂ)

/-- The measurement channel (p. 3) `Γ^E(ρ) = Σ_x Tr[E^x ρ] |x⟩⟨x|_X`, a channel from `A` to the
classical register `X` (operators `Matrix X X ℂ`, `|x⟩⟨x|` the diagonal unit). -/
noncomputable def measChannel {X : Type} [Fintype X] [DecidableEq X] (E : X → Matrix A A ℂ) :
    Matrix A A ℂ →ₗ[ℂ] Matrix X X ℂ :=
  ∑ x, ((Matrix.traceLinearMap A ℂ ℂ).comp (LinearMap.mulLeft ℂ (E x))).smulRight
    (Matrix.single x x (1 : ℂ))

/-- Channel-POVM compatibility (p. 3): `(Λ, E)` is compatible if there is a CP-instrument
`{I^x}_{x ∈ X}` (CP maps whose sum is trace preserving) with `Σ_x I^x = Λ` and
`I^{x†}(1_B) = E^x`. The last condition is stated in the equivalent dual form
`Tr I^x(ρ) = Tr[E^x ρ]` for every operator `ρ`. `Λ` is then an `E`-channel. -/
def ChannelPOVMCompatible {B X : Type} [Fintype B] [DecidableEq B] [Fintype X]
    (Λ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (E : X → Matrix A A ℂ) : Prop :=
  ∃ I : X → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ),
    (∀ x, IsCP (I x)) ∧ IsTP (∑ x, I x) ∧ (∑ x, I x = Λ) ∧
      ∀ x (ρ : Matrix A A ℂ), (I x ρ).trace = (E x * ρ).trace

/-- Joint measurability (compatibility) of two POVMs (pp. 3-4): there is a joint POVM `G^{XY}`
with `Σ_y G^{xy} = E^x` and `Σ_x G^{xy} = F^y`. -/
def JointlyMeasurable {X Y : Type} [Fintype X] [Fintype Y] (E : X → Matrix A A ℂ)
    (F : Y → Matrix A A ℂ) : Prop :=
  ∃ G : X × Y → Matrix A A ℂ, IsPOVM G ∧ (∀ x, ∑ y, G (x, y) = E x) ∧ ∀ y, ∑ x, G (x, y) = F y

end POVM

section Compat

variable {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]

/-- The partial trace `Tr_{B_{j≠i}}` over every factor of `B_1 ⋯ B_n` except `B_i`:
`(Tr_{B_{j≠i}} X)_{b b'} = Σ_{x : x_i = b} X_{x, x[i ↦ b']}`. -/
def ptraceExcept (i : Fin n) :
    Matrix ((j : Fin n) → B j) ((j : Fin n) → B j) ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ where
  toFun X := Matrix.of fun b b' =>
    ∑ x : (j : Fin n) → B j, if x i = b then X x (Function.update x i b') else 0
  map_add' X Y := by
    ext b b'
    simp only [Matrix.of_apply, Matrix.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  map_smul' c X := by
    ext b b'
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp

/-- The `i`-th marginal `Tr_{B_{j≠i}} ∘ Θ` of a joint map `Θ : L(H_A) → L(H_{B_1 ⋯ B_n})`. -/
def marginal {A : Type} [Fintype A] [DecidableEq A] (i : Fin n)
    (Θ : Matrix A A ℂ →ₗ[ℂ] Matrix ((j : Fin n) → B j) ((j : Fin n) → B j) ℂ) :
    Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ :=
  (ptraceExcept i).comp Θ

/-- **Definition 1** (p. 3). Channels `Λ^(i) : A → B_i` (`i ∈ Fin n`) are compatible if some
channel (joint channel) `Θ : A → B_1 ⋯ B_n` satisfies `Tr_{B_{j≠i}} ∘ Θ = Λ^(i)` for every `i`. -/
def Compatible {A : Type} [Fintype A] [DecidableEq A]
    (Λ : (i : Fin n) → (Matrix A A ℂ →ₗ[ℂ] Matrix (B i) (B i) ℂ)) : Prop :=
  ∃ Θ : Matrix A A ℂ →ₗ[ℂ] Matrix ((j : Fin n) → B j) ((j : Fin n) → B j) ℂ,
    IsChannel Θ ∧ ∀ i, marginal i Θ = Λ i

/-- `X_{B_i R} ⊗ 1_{B_{j≠i}}`: an operator on `B_i ⊗ R` placed on factor `i` of
`(B_1 ⋯ B_n) ⊗ R`, tensored with the identity on the other factors. -/
def embedLocal {R : Type} (i : Fin n) (X : Matrix (B i × R) (B i × R) ℂ) :
    Matrix (((j : Fin n) → B j) × R) (((j : Fin n) → B j) × R) ℂ :=
  Matrix.of fun p q => if (∀ j, j ≠ i → p.1 j = q.1 j) then X (p.1 i, p.2) (q.1 i, q.2) else 0

/-- `1_{B_1 ⋯ B_n} ⊗ V_R`. -/
def idTensor {R : Type} (V : Matrix R R ℂ) :
    Matrix (((j : Fin n) → B j) × R) (((j : Fin n) → B j) × R) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then V p.2 q.2 else 0

end Compat

section Choi

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The Choi operator (App. B, pp. 21-22) `C_{BR}(Ψ) = (Ψ ⊗ id_R)(|ϕ⟩⟨ϕ|_{AR})` with `R ≃ A`
(indexed by `A`) and the unnormalized `|ϕ⟩ = Σ_i |i⟩_A |i⟩_R` in the standard basis:
`C_{(b,r),(b',r')} = Ψ(|r⟩⟨r'|)_{b b'}`. -/
def choi (Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Matrix (B × A) (B × A) ℂ :=
  Matrix.of fun p q => Ψ (Matrix.single p.2 q.2 (1 : ℂ)) p.1 q.1

/-- The partial trace `Tr_B` of an operator on `B ⊗ R`. -/
def ptraceLeft {R : Type} (C : Matrix (B × R) (B × R) ℂ) : Matrix R R ℂ :=
  Matrix.of fun r r' => ∑ b, C (b, r) (b, r')

end Choi

/-! ## Pairs of channels as families indexed by `Fin 2`

The paper writes the RoI of a pair as `R(Λ_{A→B}, Ξ_{A→C})`: this is the family RoI for the family
`![Λ, Ξ]` with output systems `![B, C]`. -/

instance pairFintype {B C : Type} [Fintype B] [Fintype C] : ∀ i : Fin 2, Fintype (![B, C] i) :=
  Fin.cases (inferInstanceAs (Fintype B)) (Fin.cases (inferInstanceAs (Fintype C)) finZeroElim)

instance pairDecEq {B C : Type} [DecidableEq B] [DecidableEq C] :
    ∀ i : Fin 2, DecidableEq (![B, C] i) :=
  Fin.cases (inferInstanceAs (DecidableEq B)) (Fin.cases (inferInstanceAs (DecidableEq C)) finZeroElim)

/-- The pair `(Λ, Ξ)` of maps `A → B`, `A → C` as a `Fin 2`-indexed family. -/
def pairFam {A B C : Type} (Λ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (Ξ : Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ) :
    (i : Fin 2) → (Matrix A A ℂ →ₗ[ℂ] Matrix (![B, C] i) (![B, C] i) ℂ) :=
  Fin.cases Λ (Fin.cases Ξ finZeroElim)

end IncompatRoI


