-- Prove2me | Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
-- name    : QDriftCompiler_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:02.44733+00:00
-- url     : https://prove2.me/theorems/d48a37c7-08e7-5cdc-ab79-c46f7c22fb7c
-- title:
--   Hamiltonian data, Liouvillian, unitary and qDRIFT channels, sampled circuits, diamond norm and distance, controlled gates
-- statement:
--   Operators on $\mathbb C^d$ are $d\times d$ complex matrices (`Op d`); superoperators are $\mathbb C$-linear maps on them (`SuperOp d`), whose product is composition, so $\mathcal P^n$ is the $n$-fold composition (p. 6).
--
--   - `opNorm A` $=\|A\|$, the operator norm (largest singular value), the norm of $A$ as a linear map of the Euclidean space.
--   - `lam h` $=\lambda=\sum_jh_j$; `maxWeight h` $=\Lambda=\max_jh_j$ (for $L\ge1$); `hamiltonian h Hs` $=H=\sum_{j=1}^Lh_jH_j$ (Eq. (1)), terms indexed by `Fin L`.
--   - `expConj H s` is the channel $\rho\mapsto e^{isH}\rho e^{-isH}$ (sign $e^{+isH}$ as printed); `conjMap A B` is $\rho\mapsto A\rho B$.
--   - `liouvillian H` is $\mathcal L(\rho)=i(H\rho-\rho H)$ (Eq. (B2)).
--   - `qdriftChannel h Hs τ` is $\mathcal E(\rho)=\sum_j\frac{h_j}{\lambda}e^{i\tau H_j}\rho e^{-i\tau H_j}$ (Eqs. (5)-(6), (B6)); the paper takes $\tau=\lambda t/N$.
--   - `circuit Hs τ j` $=V_{\mathbf j}=\prod_{k=1}^Ne^{i\tau H_{j_k}}$ for $\mathbf j=(j_1,\dots,j_N)$, the gate of $k=1$ applied first (matrix product $e^{i\tau H_{j_N}}\cdots e^{i\tau H_{j_1}}$); `seqProb h j` $=P_{\mathbf j}=\lambda^{-N}\prod_kh_{j_k}$ (Eq. (4)).
--   - `tensorId P X` $=(\mathcal P\otimes\mathrm{id}_d)(X)$ for $X$ on $\mathbb C^d\otimes\mathbb C^d$, $\mathcal P$ on the first factor, the identity on a copy of the same dimension.
--   - `diamondNorm P` $=\|\mathcal P\|_\diamond=\sup\{\|(\mathcal P\otimes\mathrm{id}_d)(X)\|_1:\|X\|_1=1\}$ (Eq. (A2)), with $\|Y\|_1=\mathrm{Tr}\sqrt{Y^\dagger Y}$ the published `QAlgorithms.traceNorm`; `diamondDist E N` $=d_\diamond(\mathcal E,\mathcal N)=\frac12\|\mathcal E-\mathcal N\|_\diamond$ (Eq. (A1)); `traceDist ρ σ` $=d_{tr}(\rho,\sigma)=\frac12\|\rho-\sigma\|_1$ (Eq. (A3)); `IsDensity σ`: $\sigma\succeq0$, $\mathrm{Tr}\,\sigma=1$.
--   - `proj0`, `proj1` $=|0\rangle\langle0|,|1\rangle\langle1|$; `pauliX`, `pauliZ`; `controlled U` $=|0\rangle\langle0|\otimes1+|1\rangle\langle1|\otimes U$ with the control as the first tensor factor; `cnot = controlled pauliX`.
--
--   **Formalization Note.** The diamond norm is valued in $[0,\infty]$ so that it is exactly the supremum with no junk value; for a linear map on a finite-dimensional space it is finite, so it agrees with the paper's real number. The supremum runs over all operators of trace norm one, not only states, as in (A2).
-- source:
--   arXiv:1811.08017v2, Eq. (1) and Fig. 1 (p. 2), Eqs. (4)-(8) (p. 3), Eqs. (A1)-(A3) (pp. 5-6), Eqs. (B1)-(B9) (p. 6), Eq. (D1) and Fig. 3 (p. 8)

import Mathlib
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

namespace QDriftCompiler

/-!
# Hamiltonian data, superoperators, diamond norm, qDRIFT channel, controlled gates

E. Campbell, *A random compiler for fast Hamiltonian simulation*, arXiv:1811.08017v2:
p. 2 (Eq. (1), Fig. 1), p. 3 (Eqs. (4)-(8)), p. 4 (Eq. (12)), pp. 5-6 (Appendix A,
Eqs. (A1)-(A3)), p. 6 (Appendix B, Eqs. (B1)-(B9)), p. 8 (Appendix D, Eq. (D1), Fig. 3).

Operators on the system `ℂ^d` are `d × d` complex matrices (`Op d`), superoperators are
`ℂ`-linear maps `Op d →ₗ[ℂ] Op d` (`SuperOp d`); for superoperators `P * Q` is composition and
`P ^ n` is the `n`-fold composition ("`P^n` denotes `n` repeated applications", p. 6).
The trace norm `‖Y‖₁ = Tr √(Y†Y)` is the published `QAlgorithms.traceNorm`.
-/

open QAlgorithms

/-- Operators on the system `ℂ^d`. -/
abbrev Op (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Superoperators on `ℂ^d`: `ℂ`-linear maps on `Op d`. Multiplication is composition. -/
abbrev SuperOp (d : ℕ) := Op d →ₗ[ℂ] Op d

/-- The operator norm (Schatten-∞ norm), the largest singular value of a square complex matrix
(App. A, p. 5: "`‖…‖` … the operator norm … equal to the largest singular value"): the norm of
the matrix as a linear map of the Euclidean space (Mathlib's `L2Operator` norm). -/
def opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  @Norm.norm _ (Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := ι) (n := ι)).toNorm A

/-- `λ = Σ_j h_j` (p. 2). -/
def lam {L : ℕ} (h : Fin L → ℝ) : ℝ := ∑ j, h j

/-- `Λ = max_j h_j` (p. 3), for `L ≥ 1` terms. -/
def maxWeight {L : ℕ} [NeZero L] (h : Fin L → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty h

/-- The Hamiltonian `H = Σ_{j=1}^L h_j H_j` of Eq. (1) (p. 2), on any finite index type
(terms indexed by `Fin L`, i.e. `j = 0, …, L − 1` for the paper's `j = 1, …, L`). -/
def hamiltonian {ι : Type*} {L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  ∑ j, (h j : ℂ) • Hs j

/-- The superoperator `ρ ↦ A ρ B`. -/
def conjMap {d : ℕ} (A B : Op d) : SuperOp d :=
  LinearMap.mulLeft ℂ A ∘ₗ LinearMap.mulRight ℂ B

/-- The unitary channel `ρ ↦ e^{isH} ρ e^{−isH}` (Eqs. (5), (8), (B1)), sign convention
`e^{+isH}` as printed. -/
def expConj {d : ℕ} (H : Op d) (s : ℝ) : SuperOp d :=
  conjMap (NormedSpace.exp (((s : ℂ) * Complex.I) • H))
    (NormedSpace.exp ((-((s : ℂ) * Complex.I)) • H))

/-- The Liouvillian `L(ρ) = i(Hρ − ρH)` of Eq. (B2) (p. 6); `L_j` is `liouvillian (Hs j)`. -/
def liouvillian {d : ℕ} (H : Op d) : SuperOp d :=
  Complex.I • (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H)

/-- The qDRIFT channel of Eqs. (5)-(6) and (B6) (p. 3, p. 6):
`E(ρ) = Σ_j (h_j/λ) e^{iτH_j} ρ e^{−iτH_j}`, `p_j = h_j/λ`. The paper uses `τ = λt/N`. -/
def qdriftChannel {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (τ : ℝ) : SuperOp d :=
  ∑ j, (((h j / lam h : ℝ)) : ℂ) • expConj (Hs j) τ

/-- The sampled circuit of Eq. (4) (p. 3) for the sequence `j = (j_1, …, j_N)` (here
`j : Fin N → Fin L`): `V_j = Π_{k=1}^N e^{iτH_{j_k}}`, the gate for `k = 1` applied first, i.e.
the matrix product `e^{iτH_{j_N}} ⋯ e^{iτH_{j_1}}`. -/
def circuit {d L N : ℕ} (Hs : Fin L → Op d) (τ : ℝ) (j : Fin N → Fin L) : Op d :=
  (List.ofFn fun k : Fin N => NormedSpace.exp (((τ : ℂ) * Complex.I) • Hs (j k.rev))).prod

/-- The probability `P_j = λ^{−N} Π_{k=1}^N h_{j_k}` of the sequence `j` (p. 3). -/
def seqProb {L N : ℕ} (h : Fin L → ℝ) (j : Fin N → Fin L) : ℝ :=
  (lam h)⁻¹ ^ N * ∏ k, h (j k)

/-- `(P ⊗ 1l)(X)` for an operator `X` on `ℂ^d ⊗ ℂ^d` (Eq. (A2)): `P` acts on the first (system)
factor and the identity on a second copy of `ℂ^d` ("`1l` acts on the same size Hilbert space as
`P`"). Indices `(i, k)` with `i` the system and `k` the ancilla index (Kronecker order). -/
def tensorId {d : ℕ} (P : SuperOp d) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => P (Matrix.of fun i j => X (i, p.2) (j, q.2)) p.1 q.1

/-- The diamond norm of Eq. (A2) (p. 5): `‖P‖⋄ = sup_{‖X‖₁ = 1} ‖(P ⊗ 1l)(X)‖₁`, the supremum
over all operators `X` on `ℂ^d ⊗ ℂ^d` of trace norm one. It is taken in `ℝ≥0∞`, so the value
is the true supremum (no junk value of a real `sSup`); it is finite for every linear `P`. -/
def diamondNorm {d : ℕ} (P : SuperOp d) : ℝ≥0∞ :=
  ⨆ (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (_ : traceNorm X = 1),
    ENNReal.ofReal (traceNorm (tensorId P X))

/-- The diamond distance of Eq. (A1) (p. 5), with the factor `1/2`:
`d⋄(E, N) = ½ ‖E − N‖⋄`. -/
def diamondDist {d : ℕ} (E N : SuperOp d) : ℝ≥0∞ :=
  diamondNorm (E - N) / 2

/-- The trace distance `d_tr(ρ, σ) = ½ ‖ρ − σ‖₁` of Eq. (A3) (p. 6). -/
def traceDist {d : ℕ} (ρ σ : Op d) : ℝ :=
  traceNorm (ρ - σ) / 2

/-- A quantum state (density operator): positive semidefinite with unit trace. -/
def IsDensity {d : ℕ} (σ : Op d) : Prop :=
  σ.PosSemidef ∧ σ.trace = 1

/-- `|0⟩⟨0|` on a qubit. -/
def proj0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- `|1⟩⟨1|` on a qubit. -/
def proj1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- Pauli `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The controlled gate `|0⟩⟨0| ⊗ 1 + |1⟩⟨1| ⊗ U` on `ℂ² ⊗ ℂ^ι`, control qubit as the first
tensor factor (App. D, Fig. 3, p. 8). -/
def controlled {ι : Type*} [DecidableEq ι] (U : Matrix ι ι ℂ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  proj0 ⊗ₖ (1 : Matrix ι ι ℂ) + proj1 ⊗ₖ U

/-- The control-X gate `CNOT = |0⟩⟨0| ⊗ 1 + |1⟩⟨1| ⊗ X`, control first (Fig. 3(i)). -/
def cnot : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := controlled pauliX

end QDriftCompiler


