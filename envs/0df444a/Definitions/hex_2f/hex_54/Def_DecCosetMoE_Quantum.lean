-- Prove2me | Definitions.hex_2f.hex_54.Def_DecCosetMoE_Quantum
-- name    : DecCosetMoE_Quantum
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:39:11.531738+00:00
-- url     : https://prove2.me/theorems/2f546de7-e136-50af-9f0f-b9f1782c4046
-- title:
--   Quantum substrate: 𝔽₂^m, subspaces, coset states, Pauli operators, states, binary POVMs, spectral projectors, positive part
-- statement:
--   $\mathbb F_2^m$ indexes the computational basis of $m$ qubits; $\langle x,y\rangle=\sum_i x_iy_i$. An $n$-dimensional subspace is a finite set containing $0$, closed under addition, with $2^n$ elements; $A^\perp=\{y:\langle a,y\rangle=0\ \forall a\in A\}$. The coset state is $|A_{s,t}\rangle=|A|^{-1/2}\sum_{a\in A}(-1)^{\langle a,t\rangle}|a+s\rangle$. Pauli operators $X^a|x\rangle=|x\oplus a\rangle$, $Z^b|x\rangle=(-1)^{\langle b,x\rangle}|x\rangle$; $H^{\otimes m}$ the Hadamard transform; parity projectors onto $\langle v,x\rangle=b$. A state is PSD of trace one; a binary POVM is a pair of PSD operators summing to $I$ (outcomes in $\mathbb F_2$). For a Hermitian $A$, the spectral projector $1[A\in P]$ is the projector onto the span of the eigenvectors whose eigenvalue satisfies $P$ ($1[A\ge\kappa]$, $1[A\le\ell]$), and $M_+=\sum_j\max(\lambda_j,0)|v_j\rangle\langle v_j|$. The operator norm is the published one; uniform averages over finite sets.
--
--   **Formalization Note** Spectral projectors and positive parts are computed from an orthonormal eigenbasis (independent of the choice); they are $0$ on non-Hermitian input, which no statement uses.
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, §1.3 p. 13, §3.9 p. 27, Lemma 4 p. 36, §7 pp. 62–67

import Mathlib
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_31.hex_02.Def_QiOPoQ_Supplement_opNorm

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace DecCosetMoE

open QAlgorithms

/-! # Quantum-information substrate: `𝔽₂^m`, subspaces, coset states, Pauli operators,
states, binary POVMs, spectral projectors and positive parts

Amit Behera, Alper Çakan, Vipul Goyal, *Decisional Monogamy-of-Entanglement for Coset States and
Applications to Unclonable Cryptography with Correlated Challenges*, arXiv:2608.18841v2,
§1.3 (p. 13, coset states), §3.9 (p. 27), Lemma 4 (p. 36), §7 (pp. 62–67, the operator norm
`‖·‖_∞` and the positive part `M_+`).

All Hilbert spaces are finite-dimensional. The space `(ℂ²)^{⊗m}` of `m` qubits has the
computational basis `𝔽₂^m` (`F2V m`); operators are complex matrices; a register of dimension `d`
is indexed by `Fin d`, and the tensor product of two registers is indexed by the product of the
index types (`⊗ₖ` is the Kronecker product). Quantum channels are the published
`QAlgorithms.IsChannel` (finite normalized Kraus family, i.e. CPTP), and the operator norm is the
published `QiOPoQ.Supplement.opNorm` (`max_{‖v‖₂=1} ‖Mv‖₂`). -/

/-- The vector space `𝔽₂^m`; it also indexes the computational basis of `m` qubits. -/
abbrev F2V (m : ℕ) := Fin m → ZMod 2

/-- The standard inner product `⟨x, y⟩ = Σ_i x_i y_i ∈ 𝔽₂` (p. 13). -/
def ip {m : ℕ} (x y : F2V m) : ZMod 2 := ∑ i, x i * y i

/-- The sign `(−1)^b` of a bit `b ∈ 𝔽₂`. -/
def sgn (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

open Classical in
/-- A finite set `S ⊆ 𝔽₂^m` is a linear subspace: it contains `0` and is closed under addition
(over `𝔽₂` this is closure under all linear combinations). -/
def IsSubspaceF {m : ℕ} (S : Finset (F2V m)) : Prop :=
  (0 : F2V m) ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S

open Classical in
/-- The `n`-dimensional subspaces of `𝔽₂^m`, as finite sets: subspaces with `2^n` elements. -/
def subspacesDim (m n : ℕ) : Finset (Finset (F2V m)) :=
  Finset.univ.filter fun S => IsSubspaceF S ∧ S.card = 2 ^ n

open Classical in
/-- The orthogonal complement `A^⊥ = {y : ⟨a, y⟩ = 0 for all a ∈ A}`. -/
def perpF {m : ℕ} (A : Finset (F2V m)) : Finset (F2V m) :=
  Finset.univ.filter fun y => ∀ a ∈ A, ip a y = 0

/-- The uniform average `E_{a ← s}[f(a)] = (Σ_{a ∈ s} f(a)) / |s|` (sampling `a ← s` uniformly). -/
def avg {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ := (∑ a ∈ s, f a) / s.card

/-- The uniform average of a matrix-valued function. -/
def mavg {α ι : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((s.card : ℂ)⁻¹) • ∑ a ∈ s, f a

/-- The rank-one operator `|ψ⟩⟨ψ|`. -/
def ketbra {ι : Type*} (ψ : ι → ℂ) : Matrix ι ι ℂ := Matrix.of fun x y => ψ x * star (ψ y)

open Classical in
/-- **The coset state** `|A_{s,t}⟩ = |A|^{−1/2} Σ_{a ∈ A} (−1)^{⟨a,t⟩} |a + s⟩` (p. 13, p. 62),
as a vector of amplitudes indexed by the computational basis `𝔽₂^m`: the amplitude of `x` is
`(−1)^{⟨x − s, t⟩}/√|A|` if `x − s ∈ A` and `0` otherwise. -/
def cosetVec {m : ℕ} (A : Finset (F2V m)) (s t : F2V m) : F2V m → ℂ :=
  fun x => if x - s ∈ A then sgn (ip (x - s) t) / (Real.sqrt (A.card : ℝ) : ℂ) else 0

/-- The density operator `|A_{s,t}⟩⟨A_{s,t}|` of the coset state. -/
def cosetState {m : ℕ} (A : Finset (F2V m)) (s t : F2V m) : Matrix (F2V m) (F2V m) ℂ :=
  ketbra (cosetVec A s t)

open Classical in
/-- The Pauli operator `X^a`, `X^a |x⟩ = |x ⊕ a⟩` (p. 15). -/
def pauliX {m : ℕ} (a : F2V m) : Matrix (F2V m) (F2V m) ℂ :=
  Matrix.of fun y x => if y = x + a then 1 else 0

/-- The Pauli operator `Z^b`, `Z^b |x⟩ = (−1)^{⟨b,x⟩} |x⟩` (p. 15). -/
def pauliZ {m : ℕ} (b : F2V m) : Matrix (F2V m) (F2V m) ℂ :=
  Matrix.diagonal fun x => sgn (ip b x)

/-- The Hadamard transform (QFT over `𝔽₂^m`) `H^{⊗m}`, `⟨y|H^{⊗m}|x⟩ = (−1)^{⟨y,x⟩}/√(2^m)`. -/
def hadamardN (m : ℕ) : Matrix (F2V m) (F2V m) ℂ :=
  Matrix.of fun y x => sgn (ip y x) / (Real.sqrt ((2 : ℝ) ^ m) : ℂ)

open Classical in
/-- The projector onto the computational-basis vectors `x` with `⟨v, x⟩ = b`. -/
def parityProj {m : ℕ} (v : F2V m) (b : ZMod 2) : Matrix (F2V m) (F2V m) ℂ :=
  Matrix.diagonal fun x => if ip v x = b then 1 else 0

/-- A density operator (quantum state): positive semidefinite with unit trace. -/
def IsDensity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A binary POVM `{E_0, E_1}` (outcomes in `𝔽₂`): positive semidefinite, `E_0 + E_1 = I`. -/
def IsBinPOVM {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ZMod 2 → Matrix ι ι ℂ) : Prop :=
  (∀ b, (E b).PosSemidef) ∧ E 0 + E 1 = 1

open Classical in
/-- **Spectral projector** `1[A ∈ P]` of a Hermitian operator: the orthogonal projector onto the
span of the eigenvectors of `A` whose eigenvalue satisfies `P` (Lemma 4, p. 36: "the orthogonal
projector onto the subspace spanned by the eigenvectors of `A` with eigenvalues at least `κ`").
It is computed from an orthonormal eigenbasis; the result does not depend on the choice of basis.
For a non-Hermitian matrix (never used) it is `0`. -/
def specProj {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (P : ℝ → Prop) :
    Matrix ι ι ℂ :=
  if h : A.IsHermitian then
    ∑ i, if P (h.eigenvalues i) then ketbra (fun j => (h.eigenvectorBasis i) j) else 0
  else 0

/-- `1[A ≥ κ]` (Lemma 4, p. 36; threshold implementations, Definition 12, p. 29). -/
def projGE {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (κ : ℝ) : Matrix ι ι ℂ :=
  specProj A fun x => κ ≤ x

/-- `1[A ≤ ℓ]` (Lemma 4, p. 36). -/
def projLE {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (l : ℝ) : Matrix ι ι ℂ :=
  specProj A fun x => x ≤ l

/-- **The positive part** `M_+ = Σ_j max(λ_j, 0) |v_j⟩⟨v_j|` of a Hermitian operator with spectral
decomposition `M = Σ_j λ_j |v_j⟩⟨v_j|` (p. 67). `0` for a non-Hermitian matrix (never used). -/
def posPart {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  if h : M.IsHermitian then
    ∑ i, ((max (h.eigenvalues i) 0 : ℝ) : ℂ) • ketbra (fun j => (h.eigenvectorBasis i) j)
  else 0

/-- The operator norm `‖M‖_∞ = max_{‖v‖=1} ‖Mv‖` (p. 67), the published
`QiOPoQ.Supplement.opNorm`. -/
abbrev opNormInf {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) : ℝ :=
  QiOPoQ.Supplement.opNorm M

/-- The real part of the trace, `Re Tr[M]` (acceptance probabilities `Tr[Eρ]`). -/
def reTr {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : ℝ := (Matrix.trace M).re

end DecCosetMoE


