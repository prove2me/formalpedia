-- Prove2me | Definitions.hex_ef.hex_3b.Def_QMAQCMASpecForr_Basic
-- name    : QMAQCMASpecForr_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:38:28.07079+00:00
-- url     : https://prove2.me/theorems/ef3b654d-6c51-5fac-bb6d-1e5087a59156
-- title:
--   The Boolean cube, $H^{\otimes n}$, $\Pi_S$, operator norm, $\lambda_{\max}$, spectral Forrelation and strong yes instances
-- statement:
--   - $\{0,1\}^n$ is `Cube n = Fin n → Bool`; $x\oplus y$, $x\cdot y \bmod 2$, the sign $(-1)^{x\cdot y}$ and the lexicographic index of $x$ in $[N]=\{0,\dots,2^n-1\}$ (bit $0$ most significant, Section 5.1).
--   - $H^{\otimes n}$ with entries $2^{-n/2}(-1)^{x\cdot y}$; $\Pi_S=\sum_{x\in S}|x\rangle\langle x|$; $\|\cdot\|_{op}$ the operator norm of a matrix (Euclidean norms); $\|\psi\|$ the Euclidean norm; $\lambda_{\max}(A)=\sup_{\|\psi\|=1}\mathrm{Re}\langle\psi|A|\psi\rangle$; principal submatrices $M_{[\Delta]}$.
--   - A multiset $S=\{s_1,\dots,s_\ell\}$ is an $\ell$-tuple; its set of distinct elements is `elems s` (set operations, $\Pi_S$ and $\subseteq$ act on distinct elements, Section 5.3). An oracle $f:\{0,1\}^n\to\{0,1\}$ is identified with its set of $1$-inputs (Remark 5.8).
--   - **Spectral Forrelation** (Definition 5.7): $\mathrm{SF}(S,U)=\|\Pi_U H^{\otimes n}\Pi_S\|_{op}^2$; "at least $\alpha$" means $\mathrm{SF}\ge\alpha$, "at most $\alpha$" means $\mathrm{SF}\le\alpha$.
--   - **$(t_1,t_2,v)$-strong yes instance** (Definition 7.1): $\mathrm{SF}(S,U)\ge t_2$ and $\mathrm{SF}(\Delta,U)\le t_1$ for every $\Delta\subseteq S$ with $|\Delta|\le v$.
--
--   **Formalization Note** $\lambda_{\max}$ of the $0\times0$ matrix is Lean's $\sup\emptyset=0$, equal to its operator norm. Definition 7.1 prints "$\Delta\subset S$"; Section 5.3 defines "$\subseteq$" for multisets and the proof of Lemma 7.3 uses $\Delta\subseteq S$; the subset reading is used (see Theorem 6.2).
-- source:
--   arXiv:2511.09551v2, Definitions 5.7, 7.1, pp. 26, 32; Section 5.1, p. 22; Section 5.3, pp. 25-26

import Mathlib

set_option autoImplicit false

/-!
Basic objects of Bostanci, Haferkamp, Nirkhe, Zhandry, *Separating QMA from QCMA with a classical
oracle* (arXiv:2511.09551v2): the Boolean cube `{0,1}^n`, the Hadamard transform `H^{⊗n}`,
coordinate projectors `Π_S`, the operator norm, the largest eigenvalue, multisets as `ℓ`-tuples,
spectral Forrelation (Definition 5.7, p. 26) and `(t₁, t₂, v)`-strong yes instances
(Definition 7.1, p. 32).
-/

namespace QMAQCMASpecForr

open scoped BigOperators
open Matrix

/-- The Boolean cube `{0,1}^n`; `x i` is the `i`-th bit. -/
abbrev Cube (n : ℕ) : Type := Fin n → Bool

/-- The all-zero string `0^n`. -/
def zeroC (n : ℕ) : Cube n := fun _ => false

/-- Bitwise XOR `x ⊕ y`. -/
def xorC {n : ℕ} (x y : Cube n) : Cube n := fun i => xor (x i) (y i)

/-- The inner product `x · y mod 2`, as a Boolean (`true` iff odd). -/
def dotC {n : ℕ} (x y : Cube n) : Bool :=
  decide (Odd ((Finset.univ.filter fun i => x i && y i).card))

/-- The sign `(-1)^{x·y}`. -/
def sgnC {n : ℕ} (x y : Cube n) : ℂ := if dotC x y then -1 else 1

/-- The lexicographic (alphabetical) index of `x` in `[N] = {0, …, 2^n − 1}`: bit `0` is the most
significant bit (Section 5.1, "Indexing", p. 22). -/
def lexKey {n : ℕ} (x : Cube n) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ (n - 1 - (i : ℕ)) else 0

/-- The `n`-qubit Hadamard transform `H^{⊗n}`, `(H^{⊗n})_{x,y} = 2^{-n/2} (-1)^{x·y}`. -/
noncomputable def hadamard (n : ℕ) : Matrix (Cube n) (Cube n) ℂ :=
  fun x y => ((Real.sqrt (2 ^ n))⁻¹ : ℂ) * sgnC x y

/-- The coordinate projector `Π_S = ∑_{x ∈ S} |x⟩⟨x|` onto the elements of `S`. -/
noncomputable def proj {ι : Type} [DecidableEq ι] (S : Finset ι) : Matrix ι ι ℂ :=
  Matrix.diagonal fun x => if x ∈ S then 1 else 0

/-- The operator norm `‖A‖_op` of a matrix (the norm induced by the Euclidean norms; Mathlib's
`Matrix.instL2OpNormedAddCommGroup`). -/
noncomputable def opNorm {m k : Type} [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m k ℂ) : ℝ :=
  @Norm.norm (Matrix m k ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm A

/-- The Euclidean norm `‖ψ‖ = (∑_i |ψ_i|²)^{1/2}` of a vector. -/
noncomputable def vnorm {ι : Type} [Fintype ι] (ψ : ι → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖ψ i‖ ^ 2)

/-- The largest eigenvalue `λ_max(A) = sup_{‖ψ‖ = 1} Re ⟨ψ|A|ψ⟩` of a (Hermitian) matrix. For an
empty index type the supremum is over the empty set and takes Lean's value `0` (the operator norm
of the `0 × 0` matrix). -/
noncomputable def lamMax {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  ⨆ ψ : {ψ : ι → ℂ // vnorm ψ = 1}, (star ψ.1 ⬝ᵥ (A *ᵥ ψ.1)).re

/-- The principal submatrix `M_[Δ]`: rows and columns indexed by `Δ`. -/
def principal {ι : Type} (M : Matrix ι ι ℂ) (Δ : Finset ι) : Matrix Δ Δ ℂ :=
  M.submatrix (fun x => x.1) (fun x => x.1)

/-- The set `{x : f(x) = 1}` of an oracle `f : {0,1}^n → {0,1}` (Remark 5.8). -/
def support {n : ℕ} (f : Cube n → Bool) : Finset (Cube n) :=
  Finset.univ.filter fun x => f x = true

/-- The set of distinct elements of a multiset `S = {s₁, …, s_ℓ}` given as an `ℓ`-tuple
(Section 5.3: set operations, `Π_S` and `⊆` act on the distinct elements). -/
def elems {n ℓ : ℕ} (s : Fin ℓ → Cube n) : Finset (Cube n) :=
  Finset.univ.image s

/-- **Spectral Forrelation** (Definition 5.7, p. 26): `SF(S, U) = ‖Π_U · H^{⊗n} · Π_S‖²_op`.
`(S, U)` are `α`-spectrally Forrelated for `α = SF(S, U)`; "at least `α`" means `SF ≥ α` and
"at most `α`" means `SF ≤ α`. -/
noncomputable def SF {n : ℕ} (S U : Finset (Cube n)) : ℝ :=
  opNorm (proj U * hadamard n * proj S) ^ 2

/-- Spectral Forrelation of a pair of oracles `S, U : {0,1}^n → {0,1}` (Remark 5.8): that of
their sets of `1`-inputs. -/
noncomputable def SFo {n : ℕ} (S U : Cube n → Bool) : ℝ :=
  SF (support S) (support U)

/-- **`(t₁, t₂, v)`-strong yes instance** (Definition 7.1, p. 32): `(S, U)` are at least
`t₂`-spectrally Forrelated, and every subset `Δ` of the (distinct elements of) `S` with `|Δ| ≤ v`
gives a pair `(Δ, U)` that is at most `t₁`-spectrally Forrelated. (`Δ ⊆ S`, see the formalization
note of Theorem 6.2; the condition `t₁ < t₂` of the definition is a hypothesis of the theorems.) -/
def IsStrongYes {n : ℕ} (t₁ t₂ v : ℝ) (S U : Finset (Cube n)) : Prop :=
  t₂ ≤ SF S U ∧ ∀ Δ : Finset (Cube n), Δ ⊆ S → (Δ.card : ℝ) ≤ v → SF Δ U ≤ t₁

end QMAQCMASpecForr


