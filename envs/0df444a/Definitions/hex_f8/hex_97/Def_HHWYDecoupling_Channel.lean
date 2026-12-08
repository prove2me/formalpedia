-- Prove2me | Definitions.hex_f8.hex_97.Def_HHWYDecoupling_Channel
-- name    : HHWYDecoupling_Channel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:37.463015+00:00
-- url     : https://prove2.me/theorems/f89755a4-129a-566e-beb0-8780c54965d0
-- title:
--   Unit vectors, isometries, Stinespring channels $\mathrm{Tr}_E V X V^\dagger$, tensor powers and the coherent information $I_c(\phi,\mathcal N)=H(B)-H(E)$
-- statement:
--   All spaces are finite dimensional: a space is $\mathbb C^\iota$ for a finite type $\iota$, and $AB\equiv A\otimes B$ is indexed by pairs. An operator $A\to C$ is a complex matrix with rows indexed by $C$ and columns by $A$.
--
--   - A **unit vector** $|\psi\rangle$ satisfies $\langle\psi|\psi\rangle=1$; $\psi\equiv|\psi\rangle\langle\psi|$ (`ketbra`, for any vector).
--   - An **isometry** $V$ satisfies $V^\dagger V=1$; an **orthogonal projection** satisfies $P^\dagger=P=P^2$.
--   - The **channel of a Stinespring extension** $V:A\to B\otimes E$ is $\mathcal N(X)=\mathrm{Tr}_E\,VXV^\dagger$. By p. 2, a linear map is a quantum channel exactly when it arises this way.
--   - $(1^R\otimes\Lambda)(X)$ applies a map $\Lambda$ to every $R$-block of $X$ (the tensor product map for linear $\Lambda$).
--   - $X^{RE}=\mathrm{Tr}_B X^{RBE}$ is the partial trace over the middle factor.
--   - Tensor powers: $(M^{\otimes n})_{x,y}=\prod_i M_{x_iy_i}$ on $\mathrm{Fin}\,n$-tuples; $V^{\otimes n}:A^n\to B^n\otimes E^n$ for $V:A\to B\otimes E$ with the output regrouped; $|\phi\rangle^{\otimes n}$ of a bipartite vector regrouped on $A^n\otimes A'^n$.
--   - The **coherent information** of an input density matrix $\phi^{A'}$ for the channel with Stinespring extension $V_{\mathcal N}:A'\to B\otimes E$ is
--   $$I_c(\phi,\mathcal N)=H(B)_{V(\phi)}-H(E)_{V(\phi)},$$
--   the base-2 von Neumann entropies of the $B$ and $E$ marginals of $V_{\mathcal N}\phi V_{\mathcal N}^\dagger$.
--
--   **Formalization Note.** Entropy is the published `QAlgorithms.vnEntropy` (bits) and partial traces are the published `WildeQIT.partialTraceRight/Left`. The coherent information takes the isometry as its argument; the paper notes it is independent of the extension, and the theorems quantify over every isometry.
-- source:
--   Hayden, Horodecki, Winter, Yard, A decoupling approach to the quantum capacity, arXiv:quant-ph/0702005v2, Sec. 1, p. 2 (notation, Stinespring extensions, coherent information)

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace

open Matrix

namespace HHWYDecoupling

/-!
# Pure states, isometries, Stinespring channels, tensor powers and coherent information

Hayden, Horodecki, Winter, Yard, *A decoupling approach to the quantum capacity*,
arXiv:quant-ph/0702005v2, Sec. 1, p. 2 (notation, Stinespring extensions, coherent information).

All Hilbert spaces are finite dimensional (p. 2): a space is `ℂ^ι` for a finite type `ι`, a vector
is a function `ι → ℂ`, an operator is a complex matrix, and `AB ≡ A ⊗ B` is the product index type
`α × β` (Kronecker convention). Operators of `A → B` are `Matrix β α ℂ`.
-/

/-- A unit vector `|ψ⟩` (`⟨ψ|ψ⟩ = 1`). -/
def IsUnitVec {ι : Type} [Fintype ι] (ψ : ι → ℂ) : Prop :=
  star ψ ⬝ᵥ ψ = 1

/-- The rank-one operator `ψ ≡ |ψ⟩⟨ψ|` (p. 2), for any (possibly unnormalized) vector. -/
def ketbra {ι : Type} (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  vecMulVec ψ (star ψ)

/-- An isometry `V : A → C` (`V†V = 1_A`), as a matrix `Matrix γ α ℂ`. -/
def IsIsometry {α γ : Type} [Fintype α] [Fintype γ] [DecidableEq α] (V : Matrix γ α ℂ) : Prop :=
  Vᴴ * V = 1

/-- An orthogonal projection (`P† = P`, `P² = P`). -/
def IsOrthProj {α : Type} [Fintype α] (P : Matrix α α ℂ) : Prop :=
  Pᴴ = P ∧ P * P = P

/-- The channel of a Stinespring extension (p. 2): for an isometry `V : A → B ⊗ E`,
`N(X) = Tr_E (V X V†)`. By the remark on p. 2 every channel `N^{A→B}` arises this way, and a
linear map arises this way exactly when it is a quantum channel. -/
noncomputable def stinespringChannel {α β ε : Type} [Fintype α] [Fintype β] [Fintype ε]
    (V : Matrix (β × ε) α ℂ) (X : Matrix α α ℂ) : Matrix β β ℂ :=
  WildeQIT.partialTraceRight (V * X * Vᴴ)

/-- `(1_R ⊗ Λ)(X)` for a map `Λ` on operators of `A`: `Λ` applied to every `R`-block
`X_{ij} = (⟨i| ⊗ 1) X (|j⟩ ⊗ 1)` (for linear `Λ` this is the tensor product map). -/
def idTensor {ρ α β : Type} (Λ : Matrix α α ℂ → Matrix β β ℂ) (X : Matrix (ρ × α) (ρ × α) ℂ) :
    Matrix (ρ × β) (ρ × β) ℂ :=
  Matrix.of fun p q => Λ (Matrix.of fun a a' => X (p.1, a) (q.1, a')) p.2 q.2

/-- The partial trace over the middle factor `B` of an operator on `R ⊗ B ⊗ E`:
`X^{RE} = Tr_B X^{RBE}` (p. 2's convention "omitted superscripts are partial traces"). -/
def traceMid {ρ β ε : Type} [Fintype β] (X : Matrix (ρ × (β × ε)) (ρ × (β × ε)) ℂ) :
    Matrix (ρ × ε) (ρ × ε) ℂ :=
  Matrix.of fun p q => ∑ b, X (p.1, (b, p.2)) (q.1, (b, q.2))

/-- The `n`-fold tensor power `M^{⊗n}` of a (possibly rectangular) matrix, indexed by
`Fin n`-tuples: `(M^{⊗n})_{x,y} = ∏_i M_{x_i, y_i}`. -/
def tensorPowMat {α β : Type} (n : ℕ) (M : Matrix α β ℂ) : Matrix (Fin n → α) (Fin n → β) ℂ :=
  Matrix.of fun x y => ∏ i, M (x i) (y i)

/-- The `n`-fold tensor power `V^{⊗n} : A^n → B^n ⊗ E^n` of an operator `V : A → B ⊗ E`, with the
output regrouped as `B^n ⊗ E^n`: `(V^{⊗n})_{(b,e),x} = ∏_i V_{(b_i,e_i),x_i}`. -/
def isoPow {α β ε : Type} (n : ℕ) (V : Matrix (β × ε) α ℂ) :
    Matrix ((Fin n → β) × (Fin n → ε)) (Fin n → α) ℂ :=
  Matrix.of fun be x => ∏ i, V (be.1 i, be.2 i) (x i)

/-- The `n`-fold tensor power `|ϕ⟩^{⊗n}` of a bipartite vector `|ϕ⟩^{AA′}`, regrouped as a vector
on `A^n ⊗ A′^n` (p. 6, (6)): `(ϕ^{⊗n})_{(x,y)} = ∏_i ϕ_{(x_i,y_i)}`. -/
def vecPow {α α' : Type} (n : ℕ) (ϕ : α × α' → ℂ) : (Fin n → α) × (Fin n → α') → ℂ :=
  fun p => ∏ i, ϕ (p.1 i, p.2 i)

/-- The coherent information (p. 2) of an input density matrix `ϕ^{A′}` for the channel with
Stinespring extension `V_N : A′ → B ⊗ E`:
`I_c(ϕ, N) = H(B)_{V(ϕ)} − H(E)_{V(ϕ)}`, von Neumann entropies in bits (`QAlgorithms.vnEntropy`,
base 2) of the `B` and `E` marginals of `V_N ϕ V_N†`. -/
noncomputable def coherentInfo {α β ε : Type} [Fintype α] [Fintype β] [Fintype ε]
    [DecidableEq β] [DecidableEq ε] (V : Matrix (β × ε) α ℂ) (ϕ : Matrix α α ℂ) : ℝ :=
  QAlgorithms.vnEntropy (WildeQIT.partialTraceRight (V * ϕ * Vᴴ)) -
    QAlgorithms.vnEntropy (WildeQIT.partialTraceLeft (V * ϕ * Vᴴ))

end HHWYDecoupling


