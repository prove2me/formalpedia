-- Prove2me | Definitions.hex_34.hex_dd.Def_QLSSimOpt_Basic
-- name    : QLSSimOpt_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:57.164629+00:00
-- url     : https://prove2.me/theorems/34dd9f63-573d-501b-97c8-33d75f15054a
-- title:
--   Moore–Penrose pseudoinverse, kernel projector, qubit data register, block-encodings and state preparation (§2.1, Definition 2.1, p. 6)
-- statement:
--   Notation of §2.1 and Definition 2.1 (p. 6) on qubit registers.
--
--   * $M^+$ is the Moore–Penrose pseudoinverse: for Hermitian $M=U\operatorname{diag}(\lambda)U^\dagger$, $M^+=U\operatorname{diag}(\lambda^+)U^\dagger$ with $\lambda^+=\lambda^{-1}$ for $\lambda\neq0$ and $0^+=0$; in general $M^+=(M^\dagger M)^+M^\dagger$. $\Pi_{\ker M}$ is the orthogonal projector onto $\ker M$.
--   * A vector $v\in\mathbb C^d$ is stored on the $\lceil\log_2 d\rceil$-qubit data register $D$: index $j$ sits at the bit string of $j$ and every unused basis state has amplitude $0$ (`dataEmb`, `embedVec`); $G\otimes D$ uses the two-qubit component register $G$ first (`gdEmb`).
--   * **Block-encoding (Definition 2.1).** A unitary $U$ on $(\mathbb C^2)^{\otimes a}\otimes D$ (signal register first) is an $(\alpha,a,\delta)$-block-encoding of $A\in\mathbb C^{d\times d}$ (`IsBlockEncOn`) if $\alpha>0$, $\delta\ge0$, the block $B=(\langle0^a|\otimes I)U(|0^a\rangle\otimes I)$ maps the embedded copy of $\mathbb C^d$ and the span of the unused basis states each into itself, and $\|A-\alpha B|_{\mathbb C^d}\|\le\delta$. It is exact when $\delta=0$. When $d=2^n$ there are no unused states and this is literally (1).
--   * **State preparation (Problem 2.2).** $U_b$ is unitary with $U_b|0^n\rangle=|b\rangle$ (zero-padded) (`IsStatePrepOn`).
--   * Helpers: `toWires`, `zeroBlock` (the block with the first $k$ wires in $|0^k\rangle$), `ctrlMat` (one control wire), `ImplementsClean` (a circuit acting as a given operator when its extra wires start and end in $|0\rangle$), `ActsOnEmbeddedAs` (an operator acts on embedded vectors as a given matrix).
--
--   **Formalization Note** The paper never says what an exact block-encoding of $A\in\mathbb C^{d\times d}$ does on the padding states when $d$ is not a power of two. The convention chosen here (block-diagonal with respect to the embedded subspace, $A/\alpha$ on it up to $\delta$, anything of norm at most one on the padding) is used identically in all three goals. The published `QAlgorithms.IsStatePrep` normalizes $b$ and `QAlgorithms.IsBlockEncoding` omits $\alpha>0$ and the qubit layout, so they are not reused.
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, §2.1 and Definition 2.1, p. 6

import Mathlib
import Definitions.hex_6a.hex_ea.Def_QAlgorithms_Defs_LinearSystems
import Definitions.hex_af.hex_4e.Def_QAlgorithms_Defs_QuantumOutputMetrics

/-!
# Linear algebra, registers, block-encodings and state preparation

Gao, Ji and Liu, *Simultaneously Query-Optimal Quantum Linear-System Algorithm*
(arXiv:2609.33686v1), §2.1 (Notations, p. 6) and Definition 2.1 (p. 6).

Conventions (p. 6, §2.1).
* `‖·‖` is the Euclidean norm of a vector (`EuclideanSpace ℂ ι`) and the operator (spectral) norm
  of a matrix (the published `QAlgorithms.specNorm`).
* Registers are qubits: an `n`-qubit register has computational basis `Qubits n = Fin n → Bool`
  (published `QAlgorithms.Qubits`, wire `0` most significant).
* A vector `v ∈ ℂ^d` is stored on the `⌈log₂ d⌉`-qubit data register `D` "with zero amplitudes on
  unused basis states": index `j` goes to the bit string `natToBits ⌈log₂ d⌉ j` (`dataEmb d`), and
  `embedVec` puts zero amplitude on every other basis state. More generally `embedVec emb v` places a
  vector indexed by `κ` along an injective map `emb : κ ↪ ι` of basis states.
* The inner product (Mathlib's `inner ℂ`) is conjugate-linear in its first argument.
* `M⁺` is the Moore–Penrose pseudoinverse (`pinv`), and `Π_{ker M}` the orthogonal projector onto the
  kernel (`kerProj`).
-/

set_option autoImplicit false

namespace QLSSimOpt

open QAlgorithms Matrix
open scoped ComplexConjugate

/-! ### Moore–Penrose pseudoinverse and kernel projector (§2.1, p. 6) -/

/-- The Moore–Penrose pseudoinverse of a Hermitian matrix `M = U diag(λ) U*`:
`M⁺ = U diag(λ⁺) U*`, where `λ⁺ = λ⁻¹` for `λ ≠ 0` and `0⁺ = 0` (Lean's real `0⁻¹ = 0`). -/
noncomputable def pinvHerm {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) : Matrix ι ι ℂ :=
  (hM.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (((hM.eigenvalues i)⁻¹ : ℝ) : ℂ)) *
    star (hM.eigenvectorUnitary : Matrix ι ι ℂ)

/-- §2.1 (p. 6): the Moore–Penrose pseudoinverse `M⁺` of a square complex matrix, computed as
`M⁺ = (M†M)⁺ M†` with the pseudoinverse of the Hermitian matrix `M†M` from `pinvHerm`
(for `M = VΣW†` this is `WΣ⁺V†`). For Hermitian `M` it agrees with `pinvHerm`. -/
noncomputable def pinv {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  pinvHerm (isHermitian_conjTranspose_mul_self M) * Mᴴ

/-- §2.1 (p. 6): `Π_{ker M}`, the matrix of the orthogonal projection of `ℂ^ι` onto the kernel of
`M` (column `j` is the orthogonal projection of the basis vector `|j⟩` onto `ker M`). -/
noncomputable def kerProj {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j =>
    (LinearMap.ker (Matrix.toEuclideanLin M)).starProjection (EuclideanSpace.single j 1) i

/-! ### Embedding vectors into qubit registers (§2.1, p. 6) -/

/-- `natToBits n` is injective on `{0, …, 2ⁿ − 1}`. -/
theorem natToBits_injOn {n i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (h : natToBits n i = natToBits n j) : i = j := by
  have := congrArg (bitsEquivFin n) h
  simp only [natToBits, Equiv.apply_symm_apply, Fin.mk.injEq] at this
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

theorem lt_two_pow_clog {d : ℕ} (i : Fin d) : (i : ℕ) < 2 ^ Nat.clog 2 d :=
  lt_of_lt_of_le i.isLt (Nat.le_pow_clog (by norm_num) d)

/-- §2.1 (p. 6): the basis state of the `⌈log₂ d⌉`-qubit data register `D` holding index
`j ∈ {0, …, d − 1}`: the bit string of `j` (most significant wire first). -/
def dataEmb (d : ℕ) : Fin d ↪ Qubits (Nat.clog 2 d) where
  toFun j := natToBits (Nat.clog 2 d) j
  inj' i j h := Fin.ext (natToBits_injOn (lt_two_pow_clog i) (lt_two_pow_clog j) h)

/-- The basis state `|g⟩_G|j⟩_D` of the registers `G` (two qubits, component label
`g ∈ {0,1,2,3}`, §3.1, p. 10) and `D` (`⌈log₂ d⌉` qubits), as a string of `2 + ⌈log₂ d⌉` bits,
`G` first. -/
def gdEmb (d : ℕ) : Fin 4 × Fin d ↪ Qubits (2 + Nat.clog 2 d) where
  toFun p := Fin.append (natToBits 2 p.1) (natToBits (Nat.clog 2 d) p.2)
  inj' := by
    rintro ⟨g, i⟩ ⟨g', i'⟩ h
    have h1 := congrArg (fun z : Qubits (2 + Nat.clog 2 d) => (Fin.appendEquiv 2 _).symm z) h
    simp only [Equiv.symm_apply_eq] at h1
    have h2 : (natToBits 2 g, natToBits (Nat.clog 2 d) i) =
        (natToBits 2 g', natToBits (Nat.clog 2 d) i') := by
      apply (Fin.appendEquiv 2 (Nat.clog 2 d)).injective
      simpa [Fin.appendEquiv] using h
    simp only [Prod.mk.injEq] at h2
    have hg : (g : ℕ) = g' := natToBits_injOn (by have := g.isLt; norm_num at this ⊢)
      (by have := g'.isLt; norm_num at this ⊢) h2.1
    have hi : (i : ℕ) = i' :=
      natToBits_injOn (lt_two_pow_clog i) (lt_two_pow_clog i') h2.2
    simp [Fin.ext hg, Fin.ext hi]

/-- §2.1 (p. 6): `|v⟩` on a register with basis `ι`, for `v` indexed by `κ` and the injective
placement `emb : κ ↪ ι`: amplitude `v_k` on `emb k` and zero on every basis state outside the
image ("zero amplitudes on unused basis states"). Not normalized. -/
noncomputable def embedVec {κ ι : Type*} (emb : κ ↪ ι) (v : EuclideanSpace ℂ κ) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (Function.extend emb (WithLp.ofLp v) 0)

/-- The all-zero basis string `0ⁿ`. -/
def zeroBits (n : ℕ) : Qubits n := fun _ => false

/-! ### Block-encodings and state preparation (Definition 2.1, Problem 2.2, p. 6) -/

/-- Definition 2.1 (p. 6), on qubit registers. `U` is an `(α, a, δ)`-block-encoding of
`A ∈ ℂ^{κ×κ}` whose data index `k` sits at the basis state `emb k` of the data register `ι`:
`U` is a unitary on `(ℂ²)^{⊗a} ⊗ ℂ^ι` (signal register first), `α > 0`, `δ ≥ 0`, the block
`B = (⟨0^a| ⊗ I) U (|0^a⟩ ⊗ I)` maps the embedded subspace `emb(κ)` and its complement (the unused
basis states) each into itself, and `‖A − α B|_{emb(κ)}‖ ≤ δ` (operator norm).
For `ι = κ`, `emb = id` (in particular `d = 2ⁿ`) the middle clause is empty and this is literally
Definition 2.1. The encoding is exact when `δ = 0`. -/
def IsBlockEncOn {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {a : ℕ} (emb : κ ↪ ι) (α δ : ℝ) (U : Matrix (Qubits a × ι) (Qubits a × ι) ℂ)
    (A : Matrix κ κ ℂ) : Prop :=
  0 < α ∧ 0 ≤ δ ∧ U ∈ Matrix.unitaryGroup (Qubits a × ι) ℂ ∧
    (∀ y y' : ι, (y ∈ Set.range emb ↔ y' ∉ Set.range emb) →
      U (zeroBits a, y) (zeroBits a, y') = 0) ∧
    specNorm (A - (α : ℂ) • Matrix.of fun i j => U (zeroBits a, emb i) (zeroBits a, emb j)) ≤ δ

/-- Problem 2.2 (p. 6): `U` is a state-preparation unitary for `b ∈ ℂ^κ` on the `n`-qubit register
holding `κ` along `emb`: `U` is unitary and `U|0ⁿ⟩ = |b⟩` (zero-padded). -/
def IsStatePrepOn {κ : Type*} {n : ℕ} (emb : κ ↪ Qubits n) (U : Matrix (Qubits n) (Qubits n) ℂ)
    (b : EuclideanSpace ℂ κ) : Prop :=
  U ∈ Matrix.unitaryGroup (Qubits n) ℂ ∧ act U (zeroKet n) = embedVec emb b

/-- The operator `M` acting on embedded vectors as `X`: `M |v⟩ = |Xv⟩` for every `v ∈ ℂ^κ`
(vectors placed along `emb`). For `emb` a bijection this is `M = X` up to relabeling. -/
def ActsOnEmbeddedAs {κ ι : Type*} [Fintype κ] [Fintype ι] (emb : κ ↪ ι)
    (M : Matrix ι ι ℂ) (X : Matrix κ κ ℂ) : Prop :=
  ∀ v : EuclideanSpace ℂ κ, act M (embedVec emb v) = embedVec emb (act X v)

/-! ### Splitting qubit registers -/

/-- `Qubits k × Qubits m ≃ Qubits (k + m)`: the first `k` wires, then the last `m`. -/
def qsplit (k m : ℕ) : Qubits k × Qubits m ≃ Qubits (k + m) := Fin.appendEquiv k m

/-- A matrix on a product register `Qubits k × Qubits m`, viewed on the `k + m` wires. -/
def toWires {k m : ℕ} (M : Matrix (Qubits k × Qubits m) (Qubits k × Qubits m) ℂ) :
    Matrix (Qubits (k + m)) (Qubits (k + m)) ℂ :=
  Matrix.reindex (qsplit k m) (qsplit k m) M

/-- `(⟨0^k| ⊗ I) W (|0^k⟩ ⊗ I)`: the block of an operator on `k + m` wires with its first `k` wires
(signal register) in `|0^k⟩`. -/
def zeroBlock {k m : ℕ} (W : Matrix (Qubits (k + m)) (Qubits (k + m)) ℂ) :
    Matrix (Qubits m) (Qubits m) ℂ :=
  Matrix.of fun y y' => W (Fin.append (zeroBits k) y) (Fin.append (zeroBits k) y')

/-- The controlled operator `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ V` on `1 + k` wires (control wire first). -/
def ctrlMat {k : ℕ} (V : Matrix (Qubits k) (Qubits k) ℂ) :
    Matrix (Qubits (1 + k)) (Qubits (1 + k)) ℂ :=
  toWires (Matrix.of fun (p q : Qubits 1 × Qubits k) =>
    if p.1 = q.1 then (if p.1 0 then V p.2 q.2 else (1 : Matrix (Qubits k) (Qubits k) ℂ) p.2 q.2)
    else 0)

/-- `W` on `k + r` wires implements the `k`-qubit operator `V` with `r` clean ancillas:
`W (|x⟩ ⊗ |0^r⟩) = (V|x⟩) ⊗ |0^r⟩` for every basis state `x`. -/
def ImplementsClean {k r : ℕ} (W : Matrix (Qubits (k + r)) (Qubits (k + r)) ℂ)
    (V : Matrix (Qubits k) (Qubits k) ℂ) : Prop :=
  ∀ (x x' : Qubits k) (y : Qubits r),
    W (Fin.append x y) (Fin.append x' (zeroBits r)) = if y = zeroBits r then V x x' else 0

/-! ### Sanity checks -/

example : dataEmb 3 ⟨2, by norm_num⟩ = natToBits 2 2 := rfl

example {κ ι : Type*} (emb : κ ↪ ι) (v : EuclideanSpace ℂ κ) (k : κ) :
    embedVec emb v (emb k) = v k := by
  simp [embedVec, emb.injective.extend_apply]

end QLSSimOpt


