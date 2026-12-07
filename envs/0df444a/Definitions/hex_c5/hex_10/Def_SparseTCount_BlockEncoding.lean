-- Prove2me | Definitions.hex_c5.hex_10.Def_SparseTCount_BlockEncoding
-- name    : SparseTCount_BlockEncoding
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:33.713513+00:00
-- url     : https://prove2.me/theorems/c51019e8-0457-5d83-894f-deaf67fdd4b0
-- title:
--   Block encodings, row- and column-sparse matrices, $\bar s$ and singular value transformation
-- statement:
--   1. A $2^n\times2^n$ matrix is **row- and column-$s$-sparse** if every row and every column has at most $s$ nonzero entries (p. 9).
--   2. $\bar s=2^{\lceil\log_2 s\rceil}$, so $s\le\bar s\le2s$ for $s\ge1$ (p. 26).
--   3. **Block encoding** (Definition 4.3). A unitary $U$ on $a+n$ qubits is an $(\alpha,a,\varepsilon)$-block-encoding of the $n$-qubit operator $A$ if
--   $$\big\|A-\alpha(\langle0^a|\otimes I)\,U\,(|0^a\rangle\otimes I)\big\|\le\varepsilon$$
--   in operator norm. The $a$ block-encoding ancillas are the first $a$ qubits.
--   4. **Singular value transformation** (§4.2.1). For a real polynomial $P$ of degree $d$ with parity $(-1)^d$ and $A=\sum_i\sigma_i|u_i\rangle\langle v_i|$,
--   $$P^{(SV)}(A)=\begin{cases}\sum_iP(\sigma_i)|u_i\rangle\langle v_i|,&d\text{ odd},\\ \sum_iP(\sigma_i)|v_i\rangle\langle v_i|,&d\text{ even}.\end{cases}$$
--
--   These are the objects of Section 4.2 and of the block-encoding lower bound (Section 5.3).
--
--   **Formalization Note** $P^{(SV)}$ is written without a singular value decomposition: for even $P(x)=R(x^2)$ it is $R(A^\dagger A)$, for odd $P(x)=xR(x^2)$ it is $A\,R(A^\dagger A)$; both equal the sums above for every (full) decomposition. The operator norm is the published `specNorm`.
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, notation p. 9, Definition 4.3 and the standing assumptions of §4.2 (p. 26), §4.2.1 (p. 30)

import Mathlib
import Definitions.hex_f6.hex_b3.Def_SparseTCount_Circuits

namespace SparseTCount

open QAlgorithms Polynomial
open scoped Matrix

/-!
# Block encodings, sparse matrices and singular value transformation
(arXiv:2607.28260v2, p. 9, Definition 4.3 (p. 26), §4.2.1 (p. 30))
-/

/-- `A` is row- and column-`s`-sparse (p. 9): every row and every column has at most `s` nonzero
entries. -/
def IsRowColSparse {ι R : Type} [Fintype ι] [DecidableEq ι] [Zero R] [DecidableEq R]
    (A : Matrix ι ι R) (s : ℕ) : Prop :=
  (∀ i, (Finset.univ.filter fun j => A i j ≠ 0).card ≤ s) ∧
    (∀ j, (Finset.univ.filter fun i => A i j ≠ 0).card ≤ s)

/-- `s̄ = 2^{⌈log₂ s⌉}` (p. 26), so `s ≤ s̄ ≤ 2s` for `s ≥ 1`. -/
def sBar (s : ℕ) : ℕ := 2 ^ Nat.clog 2 s

/-- The top-left block `(⟨0^a| ⊗ I) U (|0^a⟩ ⊗ I)` of an operator on `a + n` qubits, the `a`
block-encoding ancillas being the first wires. -/
def block {a n : ℕ} (U : Matrix (Qubits (a + n)) (Qubits (a + n)) ℂ) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun i j => U (Fin.append (zeros a) i) (Fin.append (zeros a) j)

/-- Definition 4.3 (p. 26): the unitary `U` on `a + n` qubits is an `(α, a, ε)`-block-encoding of
the `n`-qubit operator `A`: `‖A − α (⟨0^a| ⊗ I) U (|0^a⟩ ⊗ I)‖ ≤ ε` (operator norm). -/
def IsBlockEncoding {a n : ℕ} (U : Matrix (Qubits (a + n)) (Qubits (a + n)) ℂ) (α ε : ℝ)
    (A : Matrix (Qubits n) (Qubits n) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (Qubits (a + n)) ℂ ∧ specNorm (A - (α : ℂ) • block U) ≤ ε

/-- The even-index coefficients of `P` as a polynomial in `x²`: `P(x) = R(x²)` for even `P`. -/
noncomputable def evenCoeffPoly (P : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1), C (P.coeff (2 * k)) * X ^ k

/-- The odd-index coefficients of `P`: `P(x) = x R(x²)` for odd `P`. -/
noncomputable def oddCoeffPoly (P : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1), C (P.coeff (2 * k + 1)) * X ^ k

/-- §4.2.1 (p. 30): the singular value transformation `P^{(SV)}(A)` of a degree-`d` polynomial `P`
with parity `(-1)^d`. For `A = Σ_i σ_i |u_i⟩⟨v_i|` (a full singular value decomposition),
`P^{(SV)}(A) = Σ_i P(σ_i) |u_i⟩⟨v_i|` for odd `d` and `Σ_i P(σ_i) |v_i⟩⟨v_i|` for even `d`.
Written without a decomposition: `R(A†A)` for even `d` (`P(x) = R(x²)`) and `A R(A†A)` for odd `d`
(`P(x) = x R(x²)`), which equal the two sums and do not depend on the decomposition chosen. -/
noncomputable def svt {ι : Type} [Fintype ι] [DecidableEq ι] (P : ℝ[X]) (A : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  if Even P.natDegree then aeval (Aᴴ * A) (evenCoeffPoly P)
  else A * aeval (Aᴴ * A) (oddCoeffPoly P)

end SparseTCount


