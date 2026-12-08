-- Prove2me | Definitions.hex_e3.hex_8f.Def_TransducerLCU_SparseAccess
-- name    : TransducerLCU_SparseAccess
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:30.980291+00:00
-- url     : https://prove2.me/theorems/e38fe96b-0307-5f30-ac54-9473f9d4a88f
-- title:
--   Sparse-access oracles $O_F$, $O_A$ (Eqs. (195)-(196)), the state-preparation oracle $O_b$, $\|A\|_{\max}$, $\|A\|_{1\to2}$ and the thresholds $\mu_j$, $m$
-- statement:
--   $A\in\mathbb C^{N\times N}$ is accessed only through
--   * $O_F|i,\ell\rangle=|i,f(i,\ell)\rangle$ (Eq. (195)), $f(i,\ell)$ the column of the $\ell$-th non-zero entry of row $i$. Convention: $\ell$ ranges over $[N]$ and $\ell\mapsto f(i,\ell)$ is a permutation whose first $d$ values are $d$ distinct columns covering every non-zero entry of row $i$ (zero entries may pad). So $O_F$ is unitary, and such data exist exactly when every row has at most $d$ non-zero entries.
--   * $O_A|i,k,z\rangle=|i,k,z\oplus A_{ik}\rangle$ (Eq. (196)), $z\in\{0,1\}^b$, where $A_{ik}$ is written as a $b$-bit string in a public exact encoding $\mathrm{dec}:\{0,1\}^b\to\mathbb C$.
--
--   For the linear-systems problem the family adds $O_b$, any unitary on $\mathbb C^N$ with $O_b|0\rangle=|b\rangle$ (Section 5.3).
--
--   $\|A\|_{\max}=\max_{i,k}|A_{ik}|$, $\|A\|_{1\to2}=\max_k(\sum_i|A_{ik}|^2)^{1/2}$ (p. 31). The thresholds are $\mu_j=2^j\|A\|_{1\to2}/\sqrt d$ (Eq. (198)), and $m$ is the smallest index with $\mu_m\ge\|A\|_{\max}$ (Eq. (199)). Both are computed from the values $M=\|A\|_{\max}$, $R=\|A\|_{1\to2}$ and $d$.
-- source:
--   arXiv:2609.40073v1, Section 5, Eqs. (195)-(196), p. 31; Eqs. (198)-(199), p. 32; Section 5.3, p. 35

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer

open Matrix

noncomputable section

namespace TransducerLCU

/-!
# Sparse-access oracles, `‖A‖_max`, `‖A‖_{1→2}`, the magnitude thresholds, and the QLSP oracles

arXiv:2609.40073v1, Section 5, Eqs. (195)–(196), p. 31; Section 5.1.2, Eqs. (198)–(199), p. 32;
Section 5.3, p. 35.

`A ∈ ℂ^{N×N}` (indices `Fin N`) is accessed only through

* `O_F |i, ℓ⟩ = |i, f(i, ℓ)⟩` (Eq. (195)), `f(i, ℓ)` the column of the `ℓ`-th non-zero entry of row
  `i`. Convention: the second register ranges over `Fin N` and `ℓ ↦ f(i, ℓ)` is a permutation
  `perm i` of `Fin N` whose first `d` values `f(i, 0), …, f(i, d − 1)` are `d` distinct columns that
  cover every non-zero entry of row `i` (padding with zero entries allowed); so `O_F` is unitary.
  Such data exist exactly when every row has at most `d` non-zero entries (for `A` Hermitian, also
  every column): the access structure carries the `d`-sparsity.
* `O_A |i, k, z⟩ = |i, k, z ⊕ A_ik⟩` (Eq. (196)), `z ∈ {0,1}^b`: the entry `A_ik` is written as a
  `b`-bit string `code i k` in a public exact encoding, i.e. a public decoding map
  `dec : {0,1}^b → ℂ` with `dec (code i k) = A_ik`.

The oracles `O_F`, `O_A` (each a permutation matrix) form the oracle family indexed by
`SparseOracle`; for the linear-systems problem the family `QLSPOracle` adds a state-preparation oracle
`O_b` on `Fin N`, any unitary with `O_b |0⟩ = |b⟩`.

`‖A‖_max = max_{i,k} |A_ik|`, `‖A‖_{1→2} = max_k (Σ_i |A_ik|²)^{1/2}` (p. 31). The magnitude
thresholds are `µ_j = 2^j ‖A‖_{1→2}/√d` (Eq. (198)) and `m` is the smallest index with
`µ_m ≥ ‖A‖_max` (Eq. (199)); as public quantities they are computed from the values `M = ‖A‖_max`,
`R = ‖A‖_{1→2}` and `d` (`magIndex d M R`; the set is nonempty when `R > 0`, `d ≥ 1`).
-/

/-- Sparse-access data for `A` (Eqs. (195)–(196)): the column permutations of `O_F` (first `d`
values cover the non-zero entries of each row) and the `b`-bit codes of the entries for `O_A`. -/
structure SparseAccess (N d b : ℕ) (dec : (Fin b → Bool) → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) where
  /-- `ℓ ↦ f(i, ℓ)`, a permutation of the column register. -/
  perm : Fin N → Equiv.Perm (Fin N)
  /-- `f(i, 0), …, f(i, d − 1)` cover every non-zero entry of row `i`. -/
  covers : ∀ i k, A i k ≠ 0 → ∃ ℓ : Fin N, ℓ.val < d ∧ perm i ℓ = k
  /-- The `b`-bit code of `A_ik`. -/
  code : Fin N → Fin N → (Fin b → Bool)
  /-- The codes decode to the entries. -/
  decodes : ∀ i k, dec (code i k) = A i k

/-- The two sparse-access oracles `O_F`, `O_A`. -/
inductive SparseOracle : Type
  | F
  | A
  deriving DecidableEq

/-- The register of each sparse oracle: `Fin N × Fin N` for `O_F`, `Fin N × Fin N × {0,1}^b` for
`O_A`. -/
def SparseOracle.space (N b : ℕ) : SparseOracle → Type
  | .F => Fin N × Fin N
  | .A => Fin N × Fin N × (Fin b → Bool)

instance SparseOracle.instFintypeSpace (N b : ℕ) : ∀ o, Fintype (SparseOracle.space N b o)
  | .F => inferInstanceAs (Fintype (Fin N × Fin N))
  | .A => inferInstanceAs (Fintype (Fin N × Fin N × (Fin b → Bool)))

instance SparseOracle.instDecEqSpace (N b : ℕ) : ∀ o, DecidableEq (SparseOracle.space N b o)
  | .F => inferInstanceAs (DecidableEq (Fin N × Fin N))
  | .A => inferInstanceAs (DecidableEq (Fin N × Fin N × (Fin b → Bool)))

variable {N d b : ℕ} {dec : (Fin b → Bool) → ℂ} {A : Matrix (Fin N) (Fin N) ℂ}

/-- `O_F |i, ℓ⟩ = |i, f(i, ℓ)⟩` (Eq. (195)). -/
def oracleF (acc : SparseAccess N d b dec A) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  fun x y => if x.1 = y.1 ∧ x.2 = acc.perm y.1 y.2 then 1 else 0

/-- `O_A |i, k, z⟩ = |i, k, z ⊕ A_ik⟩` (Eq. (196)), `⊕` bitwise. -/
def oracleA (acc : SparseAccess N d b dec A) :
    Matrix (Fin N × Fin N × (Fin b → Bool)) (Fin N × Fin N × (Fin b → Bool)) ℂ :=
  fun x y => if x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 = (fun t => xor (y.2.2 t) (acc.code y.1 y.2.1 t))
    then 1 else 0

/-- The sparse-access oracle family `(O_F, O_A)` of `A`. -/
def sparseOracles (acc : SparseAccess N d b dec A) :
    ∀ o : SparseOracle, Matrix (SparseOracle.space N b o) (SparseOracle.space N b o) ℂ
  | .F => oracleF acc
  | .A => oracleA acc

/-- The oracles of the linear-systems problem: `O_F`, `O_A` and the state preparation `O_b`. -/
inductive QLSPOracle : Type
  | F
  | A
  | b
  deriving DecidableEq

/-- Registers: `O_F`, `O_A` as above, `O_b` on the system `Fin N`. -/
def QLSPOracle.space (N b : ℕ) : QLSPOracle → Type
  | .F => Fin N × Fin N
  | .A => Fin N × Fin N × (Fin b → Bool)
  | .b => Fin N

instance QLSPOracle.instFintypeSpace (N b : ℕ) : ∀ o, Fintype (QLSPOracle.space N b o)
  | .F => inferInstanceAs (Fintype (Fin N × Fin N))
  | .A => inferInstanceAs (Fintype (Fin N × Fin N × (Fin b → Bool)))
  | .b => inferInstanceAs (Fintype (Fin N))

instance QLSPOracle.instDecEqSpace (N b : ℕ) : ∀ o, DecidableEq (QLSPOracle.space N b o)
  | .F => inferInstanceAs (DecidableEq (Fin N × Fin N))
  | .A => inferInstanceAs (DecidableEq (Fin N × Fin N × (Fin b → Bool)))
  | .b => inferInstanceAs (DecidableEq (Fin N))

/-- The oracle family `(O_F, O_A, O_b)` of the linear-systems problem. -/
def qlspOracles (acc : SparseAccess N d b dec A) (Ob : Matrix (Fin N) (Fin N) ℂ) :
    ∀ o : QLSPOracle, Matrix (QLSPOracle.space N b o) (QLSPOracle.space N b o) ℂ
  | .F => oracleF acc
  | .A => oracleA acc
  | .b => Ob

/-- `‖A‖_max = max_{i,k} |A_ik|` (p. 31). -/
def maxNorm {n : Type} [Fintype n] (A : Matrix n n ℂ) : ℝ := ⨆ i, ⨆ k, ‖A i k‖

/-- `‖A‖_{1→2} = max_k (Σ_i |A_ik|²)^{1/2}`, the largest column norm (p. 31). -/
def norm12 {n : Type} [Fintype n] (A : Matrix n n ℂ) : ℝ := ⨆ k, vnorm (fun i => A i k)

/-- The magnitude thresholds `µ_j = 2^j R/√d` (Eq. (198)), with `R = ‖A‖_{1→2}`. -/
def magThreshold (d : ℕ) (R : ℝ) (j : ℕ) : ℝ := 2 ^ j * R / Real.sqrt d

/-- `m`: the smallest index with `µ_m ≥ M`, `M = ‖A‖_max` (Eq. (199)). (The set is nonempty when
`R > 0` and `d ≥ 1`.) -/
def magIndex (d : ℕ) (M R : ℝ) : ℕ := sInf {j : ℕ | M ≤ magThreshold d R j}

end TransducerLCU


