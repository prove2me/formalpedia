-- Prove2me | Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
-- name    : NestedCollisionTS_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:00:08.424485+00:00
-- url     : https://prove2.me/theorems/72d20b70-ff43-5644-9163-c433b991f05f
-- title:
--   Bit strings, valid ℓ-tuples and their H-sums, the ℓ-Nested Collision Finding solution predicate, channels and query ports
-- statement:
--   - $[N]=\{0,\dots,N-1\}$ is `Fin N`. For the quantum oracles $N=2^n$: a value $y\in[2^n]$ is an $n$-bit string for $\oplus$ (`bxor`) and for the mod-2 inner product $\langle a,b\rangle$ (`bdot`, sign `sgn` $=(-1)^{\langle a,b\rangle}$), and an integer mod $N$ for sums.
--   - `avg F` is the expectation of $F$ over the uniform distribution on a finite type (a random oracle is a uniformly random function); `IsDistribution D` says $D\ge0$, $\sum D=1$.
--   - An $\ell$-tuple is $x:[\ell]\to[M]$; it is **valid** (Definition 6.1) when $0\le x_1<\dots<x_\ell<M$. Its sum is $\sum_i H(x_i)\bmod N$.
--   - `IsNestedSolution H G y (x, x')` (Definition 6.1): $x\ne x'$ are valid, both have $H$-sum $y$, and $G(x)=G(x')$.
--   - A quantum channel on a finite register $Q$ is given by Kraus operators with $\sum_i K_i^\dagger K_i=I$; `probIn ρ E` is the probability of the event $E$ when $\rho$ is measured in the computational basis.
--   - A **query port** into a register $W_k$ is a decomposition $W_k\simeq (X\times U\times W)\sqcup Z$. A standard (`stO`) or phase (`phO`) query to $F:X\to[2^k]$ through it maps $|x,u,w\rangle\mapsto|x,u\oplus F(x),w\rangle$, resp. $(-1)^{\langle u,F(x)\rangle}|x,u,w\rangle$, and is the identity on the ill-formed part $Z$. This formalizes the paper's remark (p. 14) that the algorithm disambiguates the formats of $X$ and $U$ itself.
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Section 3 (p. 13), Section 4 (pp. 14-15), Definition 6.1 (p. 26)

import Mathlib

set_option autoImplicit false

/-!
# Basic objects: bit strings, tuples, random oracles, channels, query ports

Hao, Huang, Liu, *On the Need for (Quantum) Memory with Short Outputs*, arXiv:2602.23763v3,
Section 3 (p. 13), Section 4 (pp. 14-15) and Definition 6.1 (p. 26).

Conventions.
* `[N] = {0, …, N-1}` is `Fin N`. For the quantum oracles `N = 2^n`, and a value `y : Fin (2^n)` is
  at the same time an `n`-bit string (for `⊕` and the mod-2 inner product `⟨a, b⟩`, through
  Lean's `BitVec n`, whose underlying `Fin (2^n)` is the value) and an integer mod `N`
  (for sums of oracle values, `Fin` addition).
* A random oracle `[M] → [N]` is a uniformly random function; `avg F` is the expectation of `F`
  over the uniform distribution on a finite type.
* An `ℓ`-tuple is `x : Fin ℓ → Fin M`; it is *valid* (Definition 6.1) when
  `0 ≤ x₁ < x₂ < ⋯ < x_ℓ < M`, i.e. `StrictMono x`. Its sum is `∑ᵢ H(xᵢ) mod N`.
* A quantum channel on a finite register `Q` is given by Kraus operators (`∑ Kᵢ† Kᵢ = 1`); by
  Stinespring this is exactly "a unitary on `Q ⊗ A` with a fresh ancilla `A`, then discard `A`"
  (the space-bounded model of Section 9.2, p. 52).
* A query port into a register `Wk` says how a query reads the query register `X` and the answer
  register `U` out of `Wk`: an equivalence `Wk ≃ (X × U × W) ⊕ Z`; on the `Z` part (an ill-formed
  query, e.g. an address `≥ M` in a qubit encoding) the oracle acts as the identity. This is the
  paper's remark (p. 14) that "the algorithm itself can disambiguate" the register formats.
-/

namespace NestedCollisionTS

open scoped Matrix ComplexOrder

/-! ### Bit strings `Fin (2^n)` -/

/-- `2^n ≠ 0`, so that `Fin (2^n)` is a ring (sums of oracle values mod `2^n`). -/
instance powTwoNeZero (n : ℕ) : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩

/-- Bitwise xor of two `n`-bit strings (values in `Fin (2^n)`). -/
def bxor {n : ℕ} (a b : Fin (2 ^ n)) : Fin (2 ^ n) :=
  (BitVec.ofFin a ^^^ BitVec.ofFin b).toFin

/-- The mod-2 inner product `⟨a, b⟩ ∈ {0, 1}` of two `n`-bit strings (Section 3, p. 13), as a
natural number `0` or `1`. -/
def bdot {n : ℕ} (a b : Fin (2 ^ n)) : ℕ :=
  (∑ i : Fin n, (if (a.val.testBit i.val && b.val.testBit i.val) then 1 else 0)) % 2

/-- The sign `(-1)^{⟨a, b⟩}` as a complex number. -/
noncomputable def sgn {n : ℕ} (a b : Fin (2 ^ n)) : ℂ := (-1 : ℂ) ^ (bdot a b)

/-! ### Uniform averages (random oracles) -/

/-- The expectation of `F` over the uniform distribution on the finite type `α`
(e.g. a uniformly random function `H : [M] → [N]`). -/
noncomputable def avg {α : Type*} [Fintype α] (F : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ a, F a

/-- A probability distribution on a finite type (the target distribution `𝒟` of Definition 6.1). -/
def IsDistribution {α : Type*} [Fintype α] (D : α → ℝ) : Prop :=
  (∀ a, 0 ≤ D a) ∧ ∑ a, D a = 1

/-! ### Tuples -/

/-- An `ℓ`-tuple of points of `[M]`. -/
abbrev Tup (M l : ℕ) := Fin l → Fin M

/-- Definition 6.1 (p. 26): a *valid* tuple, `0 ≤ x₁ < x₂ < ⋯ < x_ℓ < M`. -/
def IsValid {M l : ℕ} (x : Tup M l) : Prop := StrictMono x

instance {M l : ℕ} (x : Tup M l) : Decidable (IsValid x) := by
  unfold IsValid; infer_instance

/-- The sum `∑ᵢ H(xᵢ) mod N` of a tuple under `H : [M] → [N]`. -/
def tupleSum {M N l : ℕ} [NeZero N] (H : Fin M → Fin N) (x : Tup M l) : Fin N :=
  ∑ i, H (x i)

/-- Definition 6.1 (p. 26): `(x, x')` is a solution of `ℓ`-Nested Collision Finding for the
oracles `H : [M] → [N]`, `G : [M]^ℓ → [N₀]` and the target `y`: two different valid tuples, both
of `H`-sum `y mod N`, with equal `G`-values. -/
def IsNestedSolution {M N N0 l : ℕ} [NeZero N] (H : Fin M → Fin N) (G : Tup M l → Fin N0)
    (y : Fin N) (p : Tup M l × Tup M l) : Prop :=
  IsValid p.1 ∧ IsValid p.2 ∧ p.1 ≠ p.2 ∧ tupleSum H p.1 = y ∧ tupleSum H p.2 = y ∧
    G p.1 = G p.2

instance {M N N0 l : ℕ} [NeZero N] (H : Fin M → Fin N) (G : Tup M l → Fin N0) (y : Fin N)
    (p : Tup M l × Tup M l) : Decidable (IsNestedSolution H G y p) := by
  unfold IsNestedSolution; infer_instance

/-! ### Matrices, states and channels on finite registers -/

/-- The computational-basis vector `|i⟩`. -/
def ket {ι : Type*} [DecidableEq ι] (i : ι) : ι → ℂ := fun j => if j = i then 1 else 0

/-- The pure density matrix `|ψ⟩⟨ψ|`. -/
def proj {ι : Type*} (ψ : ι → ℂ) : Matrix ι ι ℂ := Matrix.of fun i j => ψ i * star (ψ j)

/-- A density matrix: positive semidefinite of trace one. -/
def IsDensity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A unit vector. -/
def IsUnitVec {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : Prop := ∑ i, Complex.normSq (ψ i) = 1

/-- The Euclidean norm `‖ψ‖` of a vector of amplitudes. -/
noncomputable def vnorm {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : ℝ :=
  Real.sqrt (∑ i, Complex.normSq (ψ i))

/-- A quantum channel (CPTP map) on the register `Q`, by a finite family of Kraus operators with
`∑ᵢ Kᵢ† Kᵢ = 1`. -/
structure Channel (Q : Type) [Fintype Q] [DecidableEq Q] where
  /-- index set of the Kraus operators -/
  ι : Type
  [fι : Fintype ι]
  /-- the Kraus operators -/
  K : ι → Matrix Q Q ℂ
  /-- trace preservation -/
  tp : ∑ i, (K i)ᴴ * K i = 1

attribute [instance] Channel.fι

/-- Apply a channel to a density matrix: `ρ ↦ ∑ᵢ Kᵢ ρ Kᵢ†`. -/
noncomputable def Channel.apply {Q : Type} [Fintype Q] [DecidableEq Q] (Φ : Channel Q)
    (ρ : Matrix Q Q ℂ) : Matrix Q Q ℂ :=
  ∑ i, Φ.K i * ρ * (Φ.K i)ᴴ

/-- `Φ ⊗ id_R`: a channel on `Q` acting on `Q × R`, the identity on `R`. -/
noncomputable def Channel.applyLeft {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R]
    [DecidableEq R] (Φ : Channel Q) (ρ : Matrix (Q × R) (Q × R) ℂ) : Matrix (Q × R) (Q × R) ℂ :=
  ∑ i, Matrix.kronecker (Φ.K i) (1 : Matrix R R ℂ) * ρ * (Matrix.kronecker (Φ.K i) 1)ᴴ

/-- The probability that a computational-basis measurement of `ρ` gives an outcome in `E`. -/
noncomputable def probIn {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) (E : ι → Prop)
    [DecidablePred E] : ℝ :=
  ∑ i ∈ Finset.univ.filter E, (ρ i i).re

/-- The permutation matrix of a bijection `σ` (`|i⟩ ↦ |σ i⟩`). -/
def permMat {ι : Type*} [DecidableEq ι] (σ : ι ≃ ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

/-- Conjugation `ρ ↦ U ρ U†`. -/
def conj {ι : Type*} [Fintype ι] (U ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ := U * ρ * Uᴴ

/-! ### Query ports -/

/-- A query port into a register `Wk` for queries with query register `X` and answer register
`U`: a decomposition `Wk ≃ (X × U × W) ⊕ Z`. Oracles act on the `X × U` part as specified and as
the identity on `W` and on the ill-formed part `Z`. -/
structure Port (Wk X U : Type) where
  /-- the rest of the register -/
  W : Type
  /-- ill-formed queries -/
  Z : Type
  [fW : Fintype W]
  [dW : DecidableEq W]
  [fZ : Fintype Z]
  [dZ : DecidableEq Z]
  /-- the decomposition -/
  e : Wk ≃ (X × U × W) ⊕ Z

attribute [instance] Port.fW Port.dW Port.fZ Port.dZ

/-- The bijection of `Wk` induced by a map `f` on the well-formed part `X × U × W`. -/
def Port.lift {Wk X U : Type} (p : Port Wk X U) (f : X × U × p.W ≃ X × U × p.W) : Wk ≃ Wk :=
  p.e.trans ((Equiv.sumCongr f (Equiv.refl p.Z)).trans p.e.symm)

/-- The standard-oracle bijection `|x, u, w⟩ ↦ |x, u ⊕ F(x), w⟩` for `F : X → [2^k]`. -/
def xorEquiv {X W : Type} {k : ℕ} (F : X → Fin (2 ^ k)) :
    X × Fin (2 ^ k) × W ≃ X × Fin (2 ^ k) × W where
  toFun t := (t.1, bxor t.2.1 (F t.1), t.2.2)
  invFun t := (t.1, bxor t.2.1 (F t.1), t.2.2)
  left_inv t := by
    rcases t with ⟨x, u, w⟩
    simp only [bxor, BitVec.ofFin_toFin, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero,
      BitVec.toFin_ofFin]
  right_inv t := by
    rcases t with ⟨x, u, w⟩
    simp only [bxor, BitVec.ofFin_toFin, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero,
      BitVec.toFin_ofFin]

/-- The standard oracle `StO_F` on a register `Wk` through a port: the permutation matrix of
`|x, u, w⟩ ↦ |x, u ⊕ F(x), w⟩` (identity on ill-formed queries). -/
def Port.stO {Wk X : Type} [DecidableEq Wk] {k : ℕ} (p : Port Wk X (Fin (2 ^ k)))
    (F : X → Fin (2 ^ k)) : Matrix Wk Wk ℂ :=
  permMat (p.lift (xorEquiv F))

/-- The phase oracle `PhO_F` on a register `Wk` through a port: the diagonal matrix
`|x, u, w⟩ ↦ (-1)^{⟨u, F(x)⟩} |x, u, w⟩` (identity on ill-formed queries); this is
`V† StO V` with `V` the Hadamard transform of the answer register (Section 4, p. 15). -/
noncomputable def Port.phO {Wk X : Type} [DecidableEq Wk] {k : ℕ} (p : Port Wk X (Fin (2 ^ k)))
    (F : X → Fin (2 ^ k)) : Matrix Wk Wk ℂ :=
  Matrix.diagonal fun w => match p.e w with
    | Sum.inl t => sgn t.2.1 (F t.1)
    | Sum.inr _ => 1

end NestedCollisionTS


