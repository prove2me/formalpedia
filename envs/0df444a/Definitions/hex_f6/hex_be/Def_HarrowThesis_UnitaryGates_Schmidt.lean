-- Prove2me | Definitions.hex_f6.hex_be.Def_HarrowThesis_UnitaryGates_Schmidt
-- name    : HarrowThesis_UnitaryGates_Schmidt
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:39:02.027639+00:00
-- url     : https://prove2.me/theorems/f6be9784-6403-52d0-9e42-ae4f51e193ce
-- title:
--   Schmidt forms of vectors, Schmidt number, operator-Schmidt number, local gates, $|\Phi_d\rangle$ and $|\Phi(M)\rangle$ (§2.1.2)
-- statement:
--   Vectors of $\mathcal H_A\otimes\mathcal H_B$ are functions $A\times B\to\mathbb C$. `IsSchmidtForm ψ λ α β`: $\psi=\sum_{i=1}^m\sqrt{\lambda_i}|\alpha_i\rangle|\beta_i\rangle$ with $\lambda_i>0$ and orthonormal $(\alpha_i)$, $(\beta_i)$ (Proposition 2.1, p. 54). The **Schmidt number** $\mathrm{Sch}(\psi)$ is the least $l$ with $\psi=\sum_{i=1}^l|\alpha'_i\rangle|\beta'_i\rangle$ (p. 55; by Proposition 2.1 it is the number of Schmidt terms); the **operator-Schmidt number** $\mathrm{Sch}(M)$ of $M\in\mathcal L(\mathcal H_A\otimes\mathcal H_B)$ is the least $m$ with $M=\sum_{i=1}^mA_i\otimes B_i$ (Eq. (2.2) and the remark on p. 56, after [Nie98]). A gate is **local** if $U=U_A\otimes U_B$ (p. 60). `maxEntVec` $|\Phi_d\rangle=d^{-1/2}\sum_x|x\rangle|x\rangle$; `applyGate` $(U_{AB}\otimes I_{A'B'})|\psi\rangle$ for Alice holding $AA'$ and Bob $BB'$; `choiState` $|\Phi(M)\rangle=(M_{AB}\otimes I_{A'B'})|\Phi_{d_A}\rangle_{AA'}|\Phi_{d_B}\rangle_{BB'}$ (Lemma 2.3, p. 56).
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Proposition 2.1, Eq. (2.2), Lemma 2.3, pp. 54–56

import Mathlib
import Definitions.hex_08.hex_3a.Def_HarrowThesis_UnitaryGates_Entropy

/-!
# Schmidt decompositions of states and operators (Harrow, §2.1.2)

Harrow, arXiv:quant-ph/0512255v1, Proposition 2.1 and Eq. (2.2), pp. 54–56, Lemma 2.3 (p. 56).
A finite-dimensional Hilbert space with an orthonormal basis indexed by a finite type `X` is
`ℂ^X` (vectors `X → ℂ`); `H_A ⊗ H_B` is `ℂ^{A × B}` and operators on it are matrices indexed by
`A × B`.
-/

open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace HarrowThesis.UnitaryGates

/-- Product vector `|α⟩|β⟩ = α ⊗ β ∈ ℂ^{X × Y}`. -/
def tensorVec {X Y : Type} (α : X → ℂ) (β : Y → ℂ) : X × Y → ℂ :=
  fun z => α z.1 * β z.2

/-- Inner product `⟨u|v⟩ = Σ_x \overline{u_x} v_x` on `ℂ^X`. -/
def braket {X : Type} [Fintype X] (u v : X → ℂ) : ℂ :=
  ∑ x, star (u x) * v x

/-- A family `(α_i)_{i < m}` is orthonormal: `⟨α_i|α_{i'}⟩ = δ_{ii′}` (p. 55: "orthogonal sets of
vectors (i.e. ⟨α_i|α_i′⟩ = δ_ii′)"). -/
def IsOrthonormalFamily {X : Type} [Fintype X] {m : ℕ} (α : Fin m → X → ℂ) : Prop :=
  ∀ i j, braket (α i) (α j) = if i = j then 1 else 0

/-- `ψ = Σ_{i=1}^m √λ_i |α_i⟩|β_i⟩` is a **Schmidt form** of `ψ` (Proposition 2.1, p. 54):
`λ_i > 0` and `(α_i)`, `(β_i)` orthonormal. For a unit vector `ψ` this is a Schmidt decomposition
(then `Σ_i λ_i = 1` holds automatically); for a non-normalized vector (Lemma 2.3) the `λ_i` are
its Schmidt coefficients, `Σ_i λ_i = ‖ψ‖²`. -/
def IsSchmidtForm {X Y : Type} [Fintype X] [Fintype Y] {m : ℕ} (ψ : X × Y → ℂ)
    (lam : Fin m → ℝ) (α : Fin m → X → ℂ) (β : Fin m → Y → ℂ) : Prop :=
  (∀ i, 0 < lam i) ∧ IsOrthonormalFamily α ∧ IsOrthonormalFamily β ∧
    ψ = ∑ i, ((Real.sqrt (lam i) : ℝ) : ℂ) • tensorVec (α i) (β i)

/-- **Schmidt number** `Sch(ψ)` of `ψ ∈ ℂ^{X × Y}` (p. 55): the least `l` such that
`ψ = Σ_{i=1}^l |α′_i⟩|β′_i⟩` with arbitrary (not necessarily orthogonal or normalized) vectors.
By Proposition 2.1 this is the number `m` of terms of a Schmidt decomposition. The set is never
empty (`card X` terms suffice). -/
noncomputable def schmidtNumber {X Y : Type} (ψ : X × Y → ℂ) : ℕ :=
  sInf {l : ℕ | ∃ (α : Fin l → X → ℂ) (β : Fin l → Y → ℂ), ψ = ∑ i, tensorVec (α i) (β i)}

/-- **Operator-Schmidt number** `Sch(M)` of `M ∈ L(H_A ⊗ H_B)` (Eq. (2.2), p. 55, after
[Nie98]): the least `m` with `M = A_1 ⊗ B_1 + ⋯ + A_m ⊗ B_m`. By the remark on p. 56 ("if
`M = A_1 ⊗ B_1 + … + A_m ⊗ B_m`, then `m ≥ Sch(M)`") this is the number of terms of the
operator-Schmidt decomposition (2.2). -/
noncomputable def opSchmidtRank {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (M : Matrix (A × B) (A × B) ℂ) : ℕ :=
  sInf {m : ℕ | ∃ (MA : Fin m → Matrix A A ℂ) (MB : Fin m → Matrix B B ℂ),
    M = ∑ i, (MA i ⊗ₖ MB i)}

/-- The bipartite gate `U` is **local**: `U = U_A ⊗ U_B` (p. 60: a nonlocal gate is one that
"cannot be written as `U = U_A ⊗ U_B`"). -/
def IsLocalGate {A B : Type} [Fintype A] [Fintype B] (U : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∃ (UA : Matrix A A ℂ) (UB : Matrix B B ℂ), U = UA ⊗ₖ UB

/-- The maximally entangled vector `|Φ_d⟩ = d^{-1/2} Σ_x |x⟩|x⟩ ∈ ℂ^{X × X}`, `d = |X|`
(p. 28). -/
noncomputable def maxEntVec (X : Type) [Fintype X] [DecidableEq X] : X × X → ℂ :=
  fun z => if z.1 = z.2 then ((Real.sqrt (Fintype.card X : ℝ))⁻¹ : ℝ) else 0

/-- `(U_{AB} ⊗ I_{A′B′})|ψ⟩` for `ψ ∈ H_{A A′ B B′}`, Alice holding `A A′` and Bob `B B′`
(vectors indexed by `(A × A′) × (B × B′)`). -/
def applyGate {A B A' B' : Type} [Fintype A] [Fintype B] (U : Matrix (A × B) (A × B) ℂ)
    (ψ : (A × A') × (B × B') → ℂ) : (A × A') × (B × B') → ℂ :=
  fun z => ∑ x : A, ∑ y : B, U (z.1.1, z.2.1) (x, y) * ψ ((x, z.1.2), (y, z.2.2))

/-- The product `|φ⟩_{AA′}|χ⟩_{BB′}` of a state of Alice's `AA′` and one of Bob's `BB′`. -/
def prodVec {A A' B B' : Type} (φ : A × A' → ℂ) (χ : B × B' → ℂ) :
    (A × A') × (B × B') → ℂ :=
  fun z => φ z.1 * χ z.2

/-- The state `|Φ(M)⟩ := (M_{AB} ⊗ I_{A′B′})|Φ_{d_A}⟩_{AA′}|Φ_{d_B}⟩_{BB′}` of Lemma 2.3 (p. 56),
with `A′ ≅ A`, `B′ ≅ B`. -/
noncomputable def choiState {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : Matrix (A × B) (A × B) ℂ) : (A × A) × (B × B) → ℂ :=
  applyGate M (prodVec (maxEntVec A) (maxEntVec B))

end HarrowThesis.UnitaryGates


