-- Prove2me | Definitions.hex_fb.hex_fe.Def_CoherentQLDPC_Code
-- name    : CoherentQLDPC_Code
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:58.841762+00:00
-- url     : https://prove2.me/theorems/fbfe4075-4800-5a99-b302-b285446b058b
-- title:
--   Stabilizer codes on $n$ qubits, Pauli words, syndrome projectors, the check graph $\Gamma$ and the distance condition
-- statement:
--   Operators on $n$ qubits are complex matrices on $P=(\mathbb C^2)^{\otimes n}$, indexed by bit strings $x\in\{0,1\}^n$. A **Pauli word** $p\in\{I,X,Y,Z\}^n$ gives the operator $\sigma_p=\bigotimes_i\sigma_{p_i}$; its **support** is the set of qubits where $p_i\neq I$ and its **weight** is the size of the support. An operator $O$ is **supported on** a set $S$ of qubits if $O=O_S\otimes I_{S^c}$.
--
--   An $[[n,k]]$ **stabilizer code with a fixed encoding** consists of
--
--   1. generators $g_j=\pm\sigma_{p_j}$, $j=1,\dots,m$, which pairwise commute;
--   2. an encoding isometry $V:A\to P$, $A=\mathbb C^{2^k}$, with $V^\dagger V=I_A$ and $VV^\dagger=P_C$, the projector onto the joint $+1$ eigenspace.
--
--   For a syndrome $s\in\{0,1\}^m$, the joint eigenprojector is
--   $$\Pi_s=\prod_{j=1}^m\tfrac12\big(I+(-1)^{s_j}g_j\big),$$
--   and the **valid syndromes** $\Sigma$ are those with $\Pi_s\neq0$; $P_C=\Pi_0$. The **syndrome** of a Pauli word records which generators it anticommutes with. The **check connectivity graph** $\Gamma$ has the qubits as vertices, two distinct qubits being adjacent when both lie in the support of a common generator. The code is **LDPC** with parameters $(w,\ell)$ when every generator has weight at most $w$ and every qubit lies in the support of at most $\ell$ generators, so that $\deg\Gamma\le\kappa=\ell(w-1)$.
--
--   The integer $d$ is **at most the code distance** when every Pauli of weight $<d$ with trivial syndrome acts on the code space as a scalar ($V^\dagger\sigma_pV=\lambda I_A$). The module also defines connected vertex sets ($G[T]$ connected, $T$ nonempty), connected components of an induced subgraph $G[X]$, and the predicate "every connected component of $G[X]$ has fewer than $b$ vertices".
--
--   These objects are the code-capacity setting of every result of the paper.
--
--   **Formalization Note** Generators carry a sign $\pm1$, so they are Hermitian Paulis. The code distance is used only through the predicate above, which the true distance satisfies, as does every smaller value.
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Sec. II A, p. 2; Appendix A, eqs. (A1), (A21), pp. 7–8; distance as used in Lemma 8, p. 10

import Mathlib

set_option autoImplicit false

open Matrix

/-!
# Stabilizer codes on `n` qubits, syndrome sectors and the check connectivity graph

Han, Zhao, Xu, Wang, Liu, *Coherent error threshold for quantum LDPC codes*, arXiv:2609.20537v1,
Sec. II A (p. 2) and Appendix A, eq. (A1), (A21) (pp. 7–8); the code distance as used in Lemma 8
(p. 10) and Lemma 16 (p. 16).

**Formalization Note.** Operators on `P = (ℂ²)^{⊗n}` are complex matrices indexed by computational
basis strings `Fin n → Fin 2`. A Pauli string is a word `p : Fin n → Fin 4` (`0 = I, 1 = X, 2 = Y,
3 = Z`); a stabilizer generator carries an additional sign `±1` (so it is Hermitian). The logical
space is `A = ℂ^{2^k}` with basis `Fin k → Fin 2`, and the encoding isometry `V : A → P` is part of
the code data, with `V†V = I_A` and `VV† = P_C = Π_0`. Syndromes are bit strings
`s : Fin m → Bool` (bit `j` is `true` when the `j`-th generator has eigenvalue `−1`); the valid
syndromes `Σ` are those with nonzero joint eigenprojector `Π_s`. The code distance enters only
through the predicate `DistanceAtLeast C d`: every Pauli of weight `< d` commuting with all
generators acts on the code space as a scalar. The true distance satisfies it, and so does every
smaller `d`.
-/

namespace CoherentQLDPC

attribute [local instance] Classical.propDecidable

/-- Computational basis strings of `n` qubits. -/
abbrev Qb (n : ℕ) : Type := Fin n → Fin 2

/-- Operators on `n` qubits, `L((ℂ²)^{⊗n})`. -/
abbrev QOp (n : ℕ) : Type := Matrix (Qb n) (Qb n) ℂ

/-- The single-qubit Pauli matrices `σ_0 = I, σ_1 = X, σ_2 = Y, σ_3 = Z`. -/
def sigma : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- A Pauli word on `n` qubits: the letter `p i ∈ {I, X, Y, Z}` acting on qubit `i`. -/
abbrev PauliWord (n : ℕ) : Type := Fin n → Fin 4

/-- The operator `⊗_i σ_{p i}` of a Pauli word. -/
def pauliOp {n : ℕ} (p : PauliWord n) : QOp n :=
  Matrix.of fun x y => ∏ i, sigma (p i) (x i) (y i)

/-- Support of a Pauli word: the qubits on which it acts nontrivially. -/
def pauliSupp {n : ℕ} (p : PauliWord n) : Finset (Fin n) :=
  Finset.univ.filter fun i => p i ≠ 0

/-- Weight of a Pauli word: the size of its support. -/
def weight {n : ℕ} (p : PauliWord n) : ℕ := (pauliSupp p).card

/-- Restriction of a basis string to a set `S` of qubits. -/
def restr {n : ℕ} (S : Finset (Fin n)) (x : Qb n) : (↥S → Fin 2) := fun i => x i

/-- An operator `O` on `n` qubits is **supported on** `S` if `O = O_S ⊗ I_{S^c}` for some operator
`O_S` on the qubits of `S`. -/
def SupportedOn {n : ℕ} (O : QOp n) (S : Finset (Fin n)) : Prop :=
  ∃ f : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ, ∀ x y : Qb n,
    O x y = if (∀ i, i ∉ S → x i = y i) then f (restr S x) (restr S y) else 0

/-- The operator norm `‖A‖` (largest singular value) of a square complex matrix. -/
noncomputable def opNorm {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) A‖

/-- An `[[n, k]]` **stabilizer code with a fixed encoding**: `m` pairwise commuting Hermitian
Pauli generators `g_j = (−1)^{sign j} ⊗_i σ_{word j i}`, and an encoding isometry
`V : ℂ^{2^k} → (ℂ²)^{⊗n}` whose range is the joint `+1` eigenspace of the generators
(Appendix A, p. 7: `P_C = V V†`, `E = Ad_V`). -/
structure StabilizerCode (n : ℕ) where
  /-- Number of stabilizer generators. -/
  m : ℕ
  /-- Pauli word of each generator. -/
  word : Fin m → PauliWord n
  /-- Sign of each generator (`true` means `−1`). -/
  sign : Fin m → Bool
  /-- Number of logical qubits. -/
  k : ℕ
  /-- Encoding isometry `V : A → P`. -/
  V : Matrix (Qb n) (Fin k → Fin 2) ℂ

namespace StabilizerCode

variable {n : ℕ} (C : StabilizerCode n)

/-- The generator `g_j = (−1)^{sign j} ⊗_i σ_{word j i}`. -/
def gen (j : Fin C.m) : QOp n := (if C.sign j then (-1 : ℂ) else 1) • pauliOp (C.word j)

/-- Joint eigenprojector `Π_s = ∏_j ½(I + (−1)^{s_j} g_j)` of syndrome `s` (eq. (A21)). -/
noncomputable def synProj (s : Fin C.m → Bool) : QOp n :=
  (List.ofFn fun j => ((1 / 2 : ℂ)) • (1 + (if s j then (-1 : ℂ) else 1) • C.gen j)).prod

/-- The valid syndromes `Σ`: those with a nonzero joint eigenprojector. -/
def Syn : Type := {s : Fin C.m → Bool // C.synProj s ≠ 0}

noncomputable instance : Fintype C.Syn := Subtype.fintype _

noncomputable instance : DecidableEq C.Syn := Classical.decEq _

/-- The projector `Π_s` of a valid syndrome. -/
noncomputable def proj (s : C.Syn) : QOp n := C.synProj s.1

/-- The code projector `P_C = Π_0`, the projector onto the joint `+1` eigenspace. -/
noncomputable def codeProj : QOp n := C.synProj fun _ => false

/-- Well-formedness of the code data: the generators pairwise commute, and `V` is an isometry
(`V†V = I`) onto the code space (`VV† = P_C`). -/
def IsValid : Prop :=
  (∀ i j, C.gen i * C.gen j = C.gen j * C.gen i) ∧ C.Vᴴ * C.V = 1 ∧ C.V * C.Vᴴ = C.codeProj

/-- **Check connectivity graph** `Γ` on the physical qubits: two distinct qubits are adjacent when
both lie in the support of a common generator (Sec. II A, Appendix A). -/
def checkGraph : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => ∃ j, x ∈ pauliSupp (C.word j) ∧ y ∈ pauliSupp (C.word j)

/-- **LDPC condition** with parameters `(w, ℓ)`: every generator has weight at most `w`, and every
qubit lies in the support of at most `ℓ` generators. -/
def IsLDPC (w ℓ : ℕ) : Prop :=
  (∀ j, weight (C.word j) ≤ w) ∧
    ∀ i : Fin n, (Finset.univ.filter fun j => i ∈ pauliSupp (C.word j)).card ≤ ℓ

/-- The **syndrome** of a Pauli word `p`: bit `j` is `true` exactly when `⊗σ_p` anticommutes with
the generator `g_j`. -/
noncomputable def syndromeOf (p : PauliWord n) : Fin C.m → Bool :=
  fun j => decide (pauliOp p * C.gen j = -(C.gen j * pauliOp p))

/-- `d` is at most the code distance: every Pauli of weight `< d` that commutes with every
generator acts on the code space as a scalar (`V† E V = λ I`). -/
def DistanceAtLeast (d : ℕ) : Prop :=
  ∀ p : PauliWord n, weight p < d → C.syndromeOf p = (fun _ => false) →
    ∃ c : ℂ, C.Vᴴ * pauliOp p * C.V = c • (1 : Matrix (Fin C.k → Fin 2) (Fin C.k → Fin 2) ℂ)

end StabilizerCode

/-- A set `T` of vertices is **connected** in `G`: it is nonempty and the induced subgraph `G[T]`
is connected. -/
def IsConnectedSet {V : Type} (G : SimpleGraph V) (T : Finset V) : Prop :=
  (G.induce (T : Set V)).Connected

/-- `K` is a **connected component** of the induced subgraph `G[X]`: `K ⊆ X` is connected and no
edge of `G` joins `K` to `X ∖ K`. -/
def IsComponentOf {V : Type} (G : SimpleGraph V) (X K : Finset V) : Prop :=
  K ⊆ X ∧ IsConnectedSet G K ∧ ∀ x ∈ K, ∀ y ∈ X, y ∉ K → ¬ G.Adj x y

/-- Every connected component of `G[X]` has fewer than `b` vertices (equivalently: every connected
subset of `X` has fewer than `b` vertices). -/
def AllComponentsSmall {V : Type} (G : SimpleGraph V) (X : Finset V) (b : ℕ) : Prop :=
  ∀ K, IsComponentOf G X K → K.card < b

end CoherentQLDPC


