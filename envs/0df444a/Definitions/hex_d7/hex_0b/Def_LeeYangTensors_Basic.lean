-- Prove2me | Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
-- name    : LeeYangTensors_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:19.95077+00:00
-- url     : https://prove2.me/theorems/d70b7a25-41ff-5298-88fc-3d239b311502
-- title:
--   Lee-Yang tensors $LY_n(\mathbf r)$, $LY(r)$, generating polynomials and index contraction
-- statement:
--   Let $\psi\in(\mathbb C^2)^{\otimes n}$ be a complex tensor with $n$ binary indices, with entries $\psi_x$ labelled by bit strings $x\in\{0,1\}^n$. Its **generating polynomial** is
--
--   $$
--   f_\psi(z)=\sum_{x\in\{0,1\}^n}\psi_x\prod_{a\in\operatorname{supp}(x)}z_a,\qquad z\in\mathbb C^n,
--   $$
--
--   and for $n=0$ (a scalar tensor) $f_\psi=\psi$.
--
--   For a tuple of positive radii $\mathbf r=(r_1,\dots,r_n)\in\mathbb R^n_+$ let $D_{\mathbf r}=D_{r_1}\times\cdots\times D_{r_n}$ be the open polydisk, $D_r=\{z\in\mathbb C:|z|<r\}$. The tensor $\psi$ is a **Lee-Yang tensor with radius $\mathbf r$**, written $\psi\in LY_n(\mathbf r)$, if $f_\psi(z)\neq0$ for every $z\in D_{\mathbf r}$. For a real $r>0$, $LY(r)=\bigcup_{n\ge0}LY_n((r,\dots,r))$; a scalar lies in $LY(r)$ iff it is nonzero.
--
--   The module also fixes the conventions used throughout the mission:
--
--   1. an $n$-qubit operator $A$ is read as the $2n$-index tensor of its matrix entries $\langle x|A|y\rangle$, the $n$ row bits first and the $n$ column bits last;
--   2. the **contraction** of a pair of indices $i<j$ of a tensor $\psi$ with $m+2$ indices is the $m$-index tensor $\phi_{x'}=\sum_{a\in\{0,1\}}\psi_x$, where $x$ is obtained from $x'$ by inserting the bit $a$ at positions $i$ and $j$, the other indices kept in order;
--   3. $\bar x$ is the bitwise complement of $x$ (the action of $X^{\otimes n}$ on labels), $|x|$ its Hamming weight;
--   4. for a tensor with $k+1$ indices, the slice $\psi_{b\,\cdot}$ fixes the first index to $b$; its generating polynomial is $A_b$ in $f_\psi(s_1,s')=s_1A_1(s')+A_0(s')$.
--
--   These are the objects every statement of the paper is phrased in.
--
--   **Formalization Note** Bit strings are functions `Fin n → Fin 2`, so index $a$ of the paper is `a - 1`. The predicate `IsLYn r ψ` includes the positivity of all radii, so membership always refers to a genuine open polydisk. In `contract ψ i j` the positions are `i : Fin (m+1)` and `j : Fin (m+2)` with `i.val < j.val`; they are the original positions of the two contracted indices.
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Section 2, Eq. (2), Definition 1 and Eq. (4), pp. 3-4; contraction as in Lemma 1 and Eq. (86), pp. 4, 31

import Mathlib

/-!
Lee-Yang tensors (Wong, Bravyi, Gosset, Liu, arXiv:2602.03605v1, Section 2, pp. 3-4):
tensors with binary indices, their generating polynomial (Eq. (2)), the classes
`LY_n(r)` (Definition 1) and `LY(r)` (Eq. (4)), operators read as tensors, and the
contraction of a pair of indices (Lemma 1).
-/

namespace LeeYangTensors

/-- A complex tensor with `n` binary indices: its entries `ψ x` are labelled by bit
strings `x ∈ {0,1}^n` (`Fin n → Fin 2`). -/
abbrev Tensor (n : ℕ) := (Fin n → Fin 2) → ℂ

/-- The generating polynomial (2): `f_ψ(z) = ∑_x ψ_x ∏_{a ∈ supp x} z_a`.
For `n = 0` the sum has the single (empty) bit string and `f_ψ = ψ`. -/
noncomputable def genPoly {n : ℕ} (ψ : Tensor n) (z : Fin n → ℂ) : ℂ :=
  ∑ x : Fin n → Fin 2, ψ x * ∏ a : Fin n, (if x a = 1 then z a else 1)

/-- Definition 1: `ψ ∈ LY_n(r)` for a radius vector `r ∈ ℝ^n_+`: all radii are positive and
the generating polynomial has no zero in the open polydisk `D_{r_1} × ⋯ × D_{r_n}`. -/
def IsLYn {n : ℕ} (r : Fin n → ℝ) (ψ : Tensor n) : Prop :=
  (∀ a, 0 < r a) ∧ ∀ z : Fin n → ℂ, (∀ a, ‖z a‖ < r a) → genPoly ψ z ≠ 0

/-- Eq. (4): `ψ ∈ LY(r)` for a real `r > 0` means `ψ ∈ LY_n((r,…,r))`, where `n` is the
number of indices of `ψ` (any `n ≥ 0`). -/
def IsLY (r : ℝ) {n : ℕ} (ψ : Tensor n) : Prop :=
  0 < r ∧ IsLYn (fun _ => r) ψ

/-- Matrices on `n` qubits, indexed by computational-basis bit strings. -/
abbrev QubitMatrix (n : ℕ) := Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ

/-- An `n`-qubit operator read as a `2n`-index tensor of its matrix entries `⟨x|A|y⟩`:
the first `n` indices are the row (output) bits `x`, the last `n` the column (input) bits `y`. -/
def opTensor {n : ℕ} (A : QubitMatrix n) : Tensor (n + n) :=
  fun w => A (fun i => w (Fin.castAdd n i)) (fun i => w (Fin.natAdd n i))

/-- Bitwise complement of a bit string (the action of `X^{⊗n}` on basis labels). -/
def flipBits {n : ℕ} (x : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun a => if x a = 0 then 1 else 0

/-- Hamming weight `|x|` of a bit string. -/
def hammingWeight {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun a => x a = 1)).card

/-- Contraction of a pair of indices `i < j` of a tensor with `m + 2` indices (Lemma 1,
Eq. (86)): `ϕ_{x'} = ∑_{a ∈ {0,1}} ψ_{x}` where `x` is `x'` with the bit `a` inserted at
position `i` and at position `j`, the remaining indices kept in order. Here `i : Fin (m+1)`
and `j : Fin (m+2)` with `i.val < j.val`; position `i` of the result of the first insertion
is not moved by the second insertion, so `i`, `j` are the original positions. -/
def contract {m : ℕ} (ψ : Tensor (m + 2)) (i : Fin (m + 1)) (j : Fin (m + 2)) : Tensor m :=
  fun x => ∑ a : Fin 2, ψ (Fin.insertNth j a (Fin.insertNth i a x))

/-- The slice `x' ↦ ψ_{b x'}` of a tensor with first index fixed to `b`. Its generating
polynomial is `A_b` in Eq. (91): `f_ψ(s_1, s') = s_1 A_1(s') + A_0(s')`. -/
def slice {k : ℕ} (ψ : Tensor (k + 1)) (b : Fin 2) : Tensor k :=
  fun x => ψ (Fin.cons b x)

end LeeYangTensors


