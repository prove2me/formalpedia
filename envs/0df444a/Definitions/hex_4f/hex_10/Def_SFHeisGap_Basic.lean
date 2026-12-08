-- Prove2me | Definitions.hex_4f.hex_10.Def_SFHeisGap_Basic
-- name    : SFHeisGap_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:09.832581+00:00
-- url     : https://prove2.me/theorems/4f1065dc-bc59-5e70-8987-e6f815e4d17b
-- title:
--   Tensors, generating polynomial, Lee-Yang tensors $LY_n(\mathbf r)$, $LY(r)$, flattening, Paulis, Gibbs state and sorted spectra
-- statement:
--   Objects of Section 1 of the paper, for $n$ qubits (bit strings $x\in\{0,1\}^n$):
--
--   1. A tensor $\psi\in(\mathbb C^2)^{\otimes n}$ (equivalently a state $|\psi\rangle=\sum_x\psi_x|x\rangle$) and an $n$-qubit operator $A$, a $2^n\times2^n$ complex matrix with entries $\langle x|A|y\rangle$; $|0^n\rangle$ is the all-zero basis vector.
--   2. The generating polynomial (Eq. (5)) $f_\psi(z)=\sum_x\psi_x z^x$, $z^x=\prod_j z_j^{x_j}$; for $n=0$, $f_\psi=\psi$.
--   3. Definition 2: $\psi\in LY_n(\mathbf r)$ iff $f_\psi(z)\neq0$ for every $z$ with $|z_j|<r_j$ for all $j$ (the open polydisk); $\psi\in LY(r)$ iff $\psi\in LY_n((r,\dots,r))$. A scalar is Lee-Yang iff it is nonzero.
--   4. The flattening of an operator $A$: the $2n$-index tensor $\psi_{xy}=\langle x|A|y\rangle$ (row bits first, then column bits); $A\in LY(r)$ iff its flattening is.
--   5. The Pauli matrices $X,Y,Z$ ($Z|0\rangle=|0\rangle$, $Z|1\rangle=-|1\rangle$) and a single-qubit operator acting on qubit $i$ ($X_i$, $Y_i$, $Z_i$).
--   6. The operator norm $\|A\|$ (largest singular value) and the Gibbs state $e^{-\beta H}/\operatorname{Tr}e^{-\beta H}$.
--   7. The eigenvalues of $A$ counted with multiplicity: the roots of the characteristic polynomial, sorted increasingly $E_1\le E_2\le\cdots\le E_{2^n}$ or decreasingly $\lambda_1\ge\lambda_2\ge\cdots\ge\lambda_{2^n}$ (real parts; for Hermitian $A$ the roots are real), and the eigenspace of a real eigenvalue $\lambda$; $\lambda$ is non-degenerate iff that space is one-dimensional.
--
--   Formalization note: radii are not required positive in the definition; every statement using $LY(r)$ has $r>0$. $E_k$ and $\lambda_k$ are meaningful for $1\le k\le2^n$.
-- source:
--   Bravyi, Gosset, Liu and Wong, Efficient quantum algorithm for Heisenberg spin systems, arXiv:2607.14401v1, Section 1, Eq. (5), Definition 2, pp. 3-4; Fact 3, p. 4; Theorems 1-2, pp. 2, 4

import Mathlib

/-!
Basic objects of Bravyi, Gosset, Liu, Wong, *Efficient quantum algorithm for Heisenberg spin
systems* (arXiv:2607.14401v1, Section 1, pp. 2-4): tensors with binary indices, `n`-qubit
operators, the computational basis vector `|0^n⟩`, the generating polynomial (Eq. (5)), Lee-Yang
tensors `LY_n(r)` (Definition 2) and `LY(r)`, the flattening of an operator, Pauli matrices on a
qubit, the operator norm, the Gibbs state and the spectrum of an operator sorted with
multiplicity. (Redefined here: the wong-2026 `LeeYangTensors.Basic` / `.Qubit` are not yet
published platform rows.)
-/

namespace SFHeisGap

open scoped Matrix.Norms.L2Operator

noncomputable section

/-- A complex tensor with `n` binary indices, `ψ ∈ (ℂ²)^{⊗n}`; its entries `ψ x` are labelled by
bit strings `x ∈ {0,1}^n` (`Fin n → Fin 2`). A state vector `|ψ⟩ = ∑_x ψ_x |x⟩` of `n` qubits is
the same object. -/
abbrev Tensor (n : ℕ) := (Fin n → Fin 2) → ℂ

/-- `n`-qubit operators: `2^n × 2^n` complex matrices indexed by computational-basis bit strings,
`A x y = ⟨x|A|y⟩`. -/
abbrev QOp (n : ℕ) := Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ

/-- The computational basis vector `|0^n⟩` (all bits `0`). -/
def ket0 (n : ℕ) : Tensor n := fun x => if x = 0 then 1 else 0

/-- The generating polynomial, Eq. (5): `f_ψ(z) = ∑_{x ∈ {0,1}^n} ψ_x z^x`,
`z^x = ∏_j z_j^{x_j}`. For `n = 0` there is a single (empty) bit string and `f_ψ = ψ`. -/
def genPoly {n : ℕ} (ψ : Tensor n) (z : Fin n → ℂ) : ℂ :=
  ∑ x : Fin n → Fin 2, ψ x * ∏ j : Fin n, z j ^ (x j).val

/-- Definition 2, Eq. (6): `ψ ∈ LY_n(r)` for a radius vector `r`: the generating polynomial has
no zero in the open polydisk `𝔻_r = 𝔻_{r_1} × ⋯ × 𝔻_{r_n}`, `𝔻_ρ = {z : |z| < ρ}`. (The paper takes
`r ∈ ℝ^n_{>0}`; every use below has positive radii.) For `n = 0` this says `ψ ≠ 0`. -/
def IsLYn {n : ℕ} (r : Fin n → ℝ) (ψ : Tensor n) : Prop :=
  ∀ z : Fin n → ℂ, (∀ j, ‖z j‖ < r j) → genPoly ψ z ≠ 0

/-- `ψ ∈ LY(r)` for a real `r > 0` (p. 4): `ψ ∈ LY_n((r, …, r))`, `n` the number of indices of
`ψ`. -/
def IsLY {n : ℕ} (r : ℝ) (ψ : Tensor n) : Prop :=
  IsLYn (fun _ => r) ψ

/-- The flattening of an `n`-qubit operator (p. 4): the `2n`-index tensor `ψ_{xy} = ⟨x|A|y⟩`;
the first `n` indices are the row bits `x`, the last `n` the column bits `y`. Its generating
polynomial is `∑_{x,y} ⟨x|A|y⟩ z^x w^y`. An operator `A` is in `LY(r)` iff
`IsLY r (flatten A)`. -/
def flatten {n : ℕ} (A : QOp n) : Tensor (n + n) :=
  fun w => A (fun i => w (Fin.castAdd n i)) (fun i => w (Fin.natAdd n i))

/-- Pauli `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- Pauli `Y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
/-- Pauli `Z`, with `Z|0⟩ = |0⟩`, `Z|1⟩ = −|1⟩`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- A single-qubit operator `U` acting on qubit `i` (identity on the other qubits), e.g.
`X_i = onQubit i pauliX`. -/
def onQubit {n : ℕ} (i : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) : QOp n :=
  Matrix.of fun x y => if (∀ k, k ≠ i → x k = y k) then U (x i) (y i) else 0

/-- The operator (spectral) norm of an `n`-qubit operator: the `ℓ²` operator norm, i.e. the
largest singular value. -/
def opNorm {n : ℕ} (A : QOp n) : ℝ := ‖A‖

/-- The Gibbs state `e^{−βH} / Tr(e^{−βH})` (Fact 3, p. 4). -/
def gibbs {n : ℕ} (β : ℝ) (H : QOp n) : QOp n :=
  (Matrix.trace (NormedSpace.exp (-(β : ℂ) • H)))⁻¹ • NormedSpace.exp (-(β : ℂ) • H)

/-- The eigenvalues of an operator `A`, counted with multiplicity and sorted increasingly:
the `2^n` roots of the characteristic polynomial of `A` (with multiplicity), real parts, sorted by
`≤`. For a Hermitian `A` all roots are real, so this is `E_1 ≤ E_2 ≤ ⋯ ≤ E_{2^n}`. -/
def eigAsc {n : ℕ} (A : QOp n) : List ℝ :=
  (A.charpoly.roots.map Complex.re).sort (· ≤ ·)

/-- `E_k` (`k ≥ 1`): the `k`-th smallest eigenvalue of `A` counted with multiplicity
(`eigE A 1 = E_1` is the ground energy, `eigE A 2 = E_2`). Meaningful for `1 ≤ k ≤ 2^n`. -/
def eigE {n : ℕ} (A : QOp n) (k : ℕ) : ℝ := (eigAsc A).getD (k - 1) 0

/-- `λ_k` (`k ≥ 1`): the `k`-th largest eigenvalue of `A` counted with multiplicity
(`λ_1 ≥ λ_2 ≥ ⋯ ≥ λ_{2^n}`, Theorem 2). Meaningful for `1 ≤ k ≤ 2^n`. -/
def eigLam {n : ℕ} (A : QOp n) (k : ℕ) : ℝ := (eigAsc A).reverse.getD (k - 1) 0

/-- The eigenspace `{v : A v = λ v}` of `A` for a real `λ`; `A` has a non-degenerate eigenvalue
`λ` iff this space has dimension `1`. -/
def eigSpace {n : ℕ} (A : QOp n) (lam : ℝ) : Submodule ℂ (Tensor n) :=
  Module.End.eigenspace (Matrix.toLin' A) (lam : ℂ)

end

end SFHeisGap


