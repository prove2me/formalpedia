-- Prove2me | Definitions.hex_de.hex_15.Def_BipartiteQS_Semigroup_AlgGroups
-- name    : BipartiteQS_Semigroup_AlgGroups
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:58:11.00788+00:00
-- url     : https://prove2.me/theorems/de15d703-8813-5cbb-84a5-b01e29358ea4
-- title:
--   $P(GL(\mathbb C^d))$, the Borel subgroup, $P(GL(\mathbb C^d))_\lambda$, the map $\langle\alpha|\mapsto f_\alpha$, reductive linear algebraic groups, invariants of $S(V)/I$
-- statement:
--   - $GL(\mathbb C^d)$ is the group of invertible complex $d\times d$ matrices. $P(GL(\mathbb C^d))$ (p. 41): functions that are polynomials with complex coefficients in the matrix entries and the inverse of the determinant, $f(g)=p(g)\det(g)^{-N}$.
--   - **Borel subgroup** $B(\mathbb C^d)$: upper triangular invertible matrices; $\lambda(b)=b_{11}^{\lambda_1}\cdots b_{dd}^{\lambda_d}$ (2.18).
--   - A representation of $GL(\mathbb C^d)$ on $\mathbb C^n$ (a homomorphism into $n\times n$ matrices) is **regular** when its matrix entries lie in $P(GL(\mathbb C^d))$, and **irreducible** when $n>0$ and the only invariant subspaces are $0$ and $\mathbb C^n$.
--   - $P(GL(\mathbb C^d))_\lambda=\{f\in P(GL(\mathbb C^d)) : f(gb)=\lambda(b)f(g)\ \forall b\in B(\mathbb C^d)\}$ (2.19), and the map (2.20) $\langle\alpha|\mapsto f_\alpha(g)=\langle\alpha|U(g)|v\rangle$; dual vectors are row vectors, with the dual action $\langle\alpha|\mapsto\langle\alpha|U(g^{-1})$.
--   - **Linear algebraic group** (p. 43): a subgroup $G\subseteq GL(\mathbb C^N)$ that is the set of common zeros of a set of polynomials in the matrix entries. Regular functions on $G$ are restrictions of elements of $P(GL(\mathbb C^N))$; a representation of $G$ on $\mathbb C^n$ is regular when its matrix entries are. $G$ is **reductive** when every finite-dimensional regular representation is completely reducible (every invariant subspace has an invariant complement).
--   - $S(V)=\mathbb C[x_1,\dots,x_q]$ for $V=\mathbb C^q$; a representation $\sigma$ of $G$ on $V$ acts by $(g\cdot p)(x)=p(\sigma(g)^{-1}x)$. A class $\varphi\in S(V)/I$ is invariant when $g\cdot p\in\varphi$ for every representative $p$ and every $g$.
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, §2.2.4, pp. 41, 43

import Mathlib

set_option autoImplicit false

/-!
# Regular functions on `GL(ℂ^d)`, the Borel subgroup, Borel–Weil spaces, linear algebraic groups

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, §2.2.4, pp. 41 (Borel subgroup, (2.18), `P(GL(ℂ^d))`, Theorem 2.9)
and 43 (linear algebraic groups, reductive groups, `S(V)`, Theorem 2.11).

Conventions.
* `GL(ℂ^d)` is `Matrix.GeneralLinearGroup (Fin d) ℂ`. A **regular** (polynomial) function on it
  (`P(GL(ℂ^d))`, p. 41) is a polynomial with complex coefficients in the matrix entries and the
  inverse of the determinant: `f(g) = p(g) · det(g)^{-N}`.
* The **Borel subgroup** `B(ℂ^d)` consists of the upper-triangular invertible matrices (p. 41);
  `λ(b) = b₁₁^{λ₁} ⋯ b_dd^{λ_d}` (2.18).
* A representation of `GL(ℂ^d)` (or of a subgroup) on `ℂ^n` is a homomorphism into `n × n`
  matrices; it is **regular** if its matrix entries are regular functions, and **irreducible**
  if `ℂ^n ≠ 0` has no invariant subspace other than `0` and `ℂ^n`.
* The **dual vectors** `⟨α| ∈ (ℂ^n)⋆` are row vectors `α : Fin n → ℂ`; the dual action is
  `U⋆(g) ⟨α| = ⟨α| U(g⁻¹)` (Definition 2.2).
* A **linear algebraic group** (p. 43) is a subgroup `G ⊆ GL(ℂ^N)` that is the set of common
  zeros of a set of polynomials in the matrix entries; a function on `G` is regular if it is the
  restriction of a regular function on `GL(ℂ^N)`. `G` is **reductive** if every
  finite-dimensional regular representation is completely reducible (every invariant subspace
  has an invariant complement).
* `S(V) = ℂ[x₁, …, x_q]` is the algebra of polynomial functions on `V = ℂ^q`; a representation
  `σ` of `G` on `V` acts on it by `(g · p)(x) = p(σ(g)⁻¹ x)`.
-/

namespace BipartiteQS.Semigroup

open Matrix

/-- `GL(ℂ^d)`. -/
abbrev GLd (d : ℕ) := Matrix.GeneralLinearGroup (Fin d) ℂ

/-- The matrix entries of `g ∈ GL(ℂ^d)`, as a point of `ℂ^{d×d}`. -/
def entries {d : ℕ} (g : GLd d) : Fin d × Fin d → ℂ := fun ij => (g : Matrix (Fin d) (Fin d) ℂ) ij.1 ij.2

/-- `f ∈ P(GL(ℂ^d))` (p. 41): `f` is a polynomial with complex coefficients in the matrix
entries of `g` and the inverse of the determinant. -/
def IsRegularFn {d : ℕ} (f : GLd d → ℂ) : Prop :=
  ∃ (p : MvPolynomial (Fin d × Fin d) ℂ) (N : ℕ), ∀ g : GLd d,
    f g = MvPolynomial.eval (entries g) p * ((g : Matrix (Fin d) (Fin d) ℂ).det)⁻¹ ^ N

/-- `b` lies in the **Borel subgroup** `B(ℂ^d)` of upper-triangular matrices (p. 41). -/
def IsBorel {d : ℕ} (b : GLd d) : Prop :=
  ∀ i j : Fin d, j < i → (b : Matrix (Fin d) (Fin d) ℂ) i j = 0

/-- The character `λ(b) = b₁₁^{λ₁} ⋯ b_dd^{λ_d}` of (2.18), p. 41. -/
noncomputable def weightChar {d : ℕ} (la : Fin d → ℤ) (b : GLd d) : ℂ :=
  ∏ i, ((b : Matrix (Fin d) (Fin d) ℂ) i i) ^ (la i)

/-- A representation `ρ` of `GL(ℂ^d)` on `ℂ^n` is **regular**: its matrix entries lie in
`P(GL(ℂ^d))`. -/
def IsRegularRep {d n : ℕ} (ρ : GLd d →* Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j : Fin n, IsRegularFn fun g => ρ g i j

/-- A representation `ρ` of a group `H` on `ℂ^n` (as a homomorphism into matrices) is
**irreducible**: `ℂ^n ≠ 0`, and the only invariant subspaces are `0` and `ℂ^n`. -/
def IsIrreducibleMatRep {H : Type} [Monoid H] {n : ℕ} (ρ : H →* Matrix (Fin n) (Fin n) ℂ) :
    Prop :=
  0 < n ∧ ∀ W : Submodule ℂ (Fin n → ℂ), (∀ g : H, ∀ v ∈ W, ρ g *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤

/-- The space `P(GL(ℂ^d))_λ` (Theorem 2.9, p. 41): regular functions with
`f(g b) = λ(b) f(g)` for all `b ∈ B(ℂ^d)` (2.19). -/
def borelWeilSpace {d : ℕ} (la : Fin d → ℤ) : Set (GLd d → ℂ) :=
  {f | IsRegularFn f ∧ ∀ g b : GLd d, IsBorel b → f (g * b) = weightChar la b * f g}

/-- The map (2.20), p. 41: `⟨α| ↦ f_α`, `f_α(g) = ⟨α| U(g) |v⟩`. -/
def bwMap {d n : ℕ} (ρ : GLd d →* Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (α : Fin n → ℂ) :
    GLd d → ℂ :=
  fun g => α ⬝ᵥ (ρ g *ᵥ v)

/-- `G ⊆ GL(ℂ^N)` is a **linear algebraic group** (p. 43): the set of common zeros of a set of
polynomials in the matrix entries. -/
def IsLinearAlgebraicGroup {N : ℕ} (G : Subgroup (GLd N)) : Prop :=
  ∃ A : Set (MvPolynomial (Fin N × Fin N) ℂ),
    ∀ g : GLd N, g ∈ G ↔ ∀ f ∈ A, MvPolynomial.eval (entries g) f = 0

/-- A function on `G ⊆ GL(ℂ^N)` is **regular**: the restriction of a function in
`P(GL(ℂ^N))`. -/
def IsRegularOn {N : ℕ} (G : Subgroup (GLd N)) (f : G → ℂ) : Prop :=
  ∃ F : GLd N → ℂ, IsRegularFn F ∧ ∀ g : G, f g = F g

/-- A representation of `G ⊆ GL(ℂ^N)` on `ℂ^n` is **regular** (acts polynomially): its matrix
entries are regular functions on `G`. -/
def IsRegularRepOn {N n : ℕ} (G : Subgroup (GLd N)) (σ : G →* Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j : Fin n, IsRegularOn G fun g => σ g i j

/-- `G` is **reductive** (p. 43): every finite-dimensional regular representation of `G` is
completely reducible, i.e. every invariant subspace has an invariant complement. -/
def IsReductive {N : ℕ} (G : Subgroup (GLd N)) : Prop :=
  ∀ (n : ℕ) (σ : G →* Matrix (Fin n) (Fin n) ℂ), IsRegularRepOn G σ →
    ∀ W : Submodule ℂ (Fin n → ℂ), (∀ g : G, ∀ v ∈ W, σ g *ᵥ v ∈ W) →
      ∃ W' : Submodule ℂ (Fin n → ℂ), IsCompl W W' ∧ ∀ g : G, ∀ v ∈ W', σ g *ᵥ v ∈ W'

/-- The action of `g ∈ G` on `S(V) = ℂ[x₁, …, x_q]` induced by a representation `σ` on
`V = ℂ^q`: `(g · p)(x) = p(σ(g)⁻¹ x)`, i.e. the substitution `xᵢ ↦ ∑ⱼ σ(g⁻¹)ᵢⱼ xⱼ`. -/
noncomputable def polyAct {H : Type} [Group H] {q : ℕ} (σ : H →* Matrix (Fin q) (Fin q) ℂ)
    (g : H) : MvPolynomial (Fin q) ℂ →ₐ[ℂ] MvPolynomial (Fin q) ℂ :=
  MvPolynomial.aeval fun i => ∑ j, MvPolynomial.C (σ g⁻¹ i j) * MvPolynomial.X j

/-- `φ ∈ (S(V)/I)^G`: the class `φ` is fixed by the induced action, `g · p ∈ φ` for every
representative `p` of `φ` and every `g`. -/
def IsInvariantClass {H : Type} [Group H] {q : ℕ} (σ : H →* Matrix (Fin q) (Fin q) ℂ)
    (I : Ideal (MvPolynomial (Fin q) ℂ)) (φ : MvPolynomial (Fin q) ℂ ⧸ I) : Prop :=
  ∀ (g : H) (p : MvPolynomial (Fin q) ℂ), Ideal.Quotient.mk I p = φ →
    Ideal.Quotient.mk I (polyAct σ g p) = φ

end BipartiteQS.Semigroup


