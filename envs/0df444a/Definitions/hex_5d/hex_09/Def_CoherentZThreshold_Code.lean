-- Prove2me | Definitions.hex_5d.hex_09.Def_CoherentZThreshold_Code
-- name    : CoherentZThreshold_Code
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:20:10.049299+00:00
-- url     : https://prove2.me/theorems/5d09b285-e488-5f6c-aff5-66bfad06215b
-- title:
--   Binary vectors, CSS codes, $(r,c)$-QLDPC codes, the code distance $d$ and $d_Z$
-- statement:
--   Vectors in $\mathbb F_2^N$ are row vectors with support $\mathrm{supp}(\mathbf x)=\{j:x_j=1\}$ (1) and Hamming weight $\mathrm{wt}(\mathbf x)=|\mathrm{supp}(\mathbf x)|$ (2); $\mathbf 1_\gamma$ is the indicator vector of $\gamma\subseteq[N]$.
--
--   A **CSS code** with $n$ data qubits consists of $H_X\in\mathbb F_2^{m_X\times n}$ and $H_Z\in\mathbb F_2^{m_Z\times n}$ of full row rank with $H_ZH_X^\top=0$, $k=n-m_X-m_Z$ (5), and logical matrices $O_X,O_Z\in\mathbb F_2^{k\times n}$ with $O_ZH_X^\top=0$ (7), $O_XH_Z^\top=0$ (8), $O_XO_Z^\top=I_k$ (9). It is **$(r,c)$-QLDPC** if every row of $H_X$ and $H_Z$ has weight at most $r$ and every column at most $c$.
--
--   The **code distance** $d$ is the minimum weight of a Pauli operator in the normalizer $\mathcal N(\mathcal S)$ of the stabilizer group but not in $\mathcal S\cdot\mathcal Z$; for a Pauli $P\propto X(\mathbf x)Z(\mathbf z)$ this means $H_Z\mathbf x^\top=0$, $H_X\mathbf z^\top=0$ and not ($\mathbf x\in\mathrm{row}(H_X)$ and $\mathbf z\in\mathrm{row}(H_Z)$), and its weight is the number of $j$ with $x_j\ne0$ or $z_j\ne0$. The minimum weight of a nontrivial logical Z operator is
--   $$d_Z=\min\{\mathrm{wt}(\mathbf e):\mathbf eH_X^\top=0,\ \mathbf eO_X^\top\ne0\}\quad(16).$$
--
--   **Formalization Note** $\mathbb F_2^N$ is `Fin N → ZMod 2`; $\mathbf eH_X^\top$ is `H_X *ᵥ e` and $\mathbf yH_X$ is `y ᵥ* H_X`. Full row rank is linear independence of the rows; (5) is stated as $k+m_X+m_Z=n$. Paulis are encoded symplectically (phases dropped). Both minima are `sInf` in ℕ; they are taken over nonempty sets whenever $k\ge1$, and every statement that uses them assumes $k\ge1$.
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Sec. II A–B, Eqs. (1)–(2), (4)–(9), (15)–(16), p. 3–4

import Mathlib

open Matrix

namespace CoherentZThreshold

/-!
# Binary vectors, CSS codes, (r, c)-QLDPC codes and the two distances

Tamiya and Koashi, *Proof of a positive coherent-error threshold for topological quantum codes*,
arXiv:2609.20708v1, Sec. II A–B, Eqs. (1)–(2), (4)–(9), (15)–(16), pp. 3–4.

Conventions. `𝔽₂ⁿ` is `Fin n → ZMod 2`; vectors are row vectors, so the paper's `e H_Xᵀ` is
`H_X *ᵥ e` and the paper's `y H_X` is `y ᵥ* H_X`. A Pauli operator `α ⊗ⱼ Pⱼ` is recorded, up to its
phase `α`, by its symplectic pair `(x | z) ∈ 𝔽₂ⁿ × 𝔽₂ⁿ` with `P ∝ X(x) Z(z)`.
-/

/-- `𝔽₂^N`, the binary row vectors of length `N`. -/
abbrev F2Vec (N : ℕ) : Type := Fin N → ZMod 2

/-- Eq. (1): the support `supp(x) = {j : x_j = 1}`. -/
def supp {N : ℕ} (x : F2Vec N) : Finset (Fin N) := Finset.univ.filter fun j => x j = 1

/-- Eq. (2): the Hamming weight `wt(x) = |supp(x)|`. -/
def wt {N : ℕ} (x : F2Vec N) : ℕ := (supp x).card

/-- The indicator vector `1_γ ∈ 𝔽₂ⁿ` of a set of positions `γ` (Sec. VII A, p. 13). -/
def indicator {N : ℕ} (γ : Finset (Fin N)) : F2Vec N := fun j => if j ∈ γ then 1 else 0

/-- Sec. II B, pp. 3–4: a CSS code with `n` data qubits, `m_X` X-type and `m_Z` Z-type stabilizer
generators and `k` logical qubits. `H_X ∈ 𝔽₂^{m_X×n}`, `H_Z ∈ 𝔽₂^{m_Z×n}` have linearly independent
rows (full row rank), the generators commute (`H_Z H_Xᵀ = 0`), `k = n − m_X − m_Z` (5), and the
fixed logical operator matrices `O_X, O_Z ∈ 𝔽₂^{k×n}` satisfy (7)–(9). -/
structure CSSCode (n mX mZ k : ℕ) where
  /-- X-type parity-check matrix; its `i`-th row is `h_X^{(i)}`. -/
  HX : Matrix (Fin mX) (Fin n) (ZMod 2)
  /-- Z-type parity-check matrix; its `i`-th row is `h_Z^{(i)}`. -/
  HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)
  /-- Logical X operators (rows). -/
  OX : Matrix (Fin k) (Fin n) (ZMod 2)
  /-- Logical Z operators (rows). -/
  OZ : Matrix (Fin k) (Fin n) (ZMod 2)
  /-- `H_X` has full row rank. -/
  HX_indep : LinearIndependent (ZMod 2) fun i => HX i
  /-- `H_Z` has full row rank. -/
  HZ_indep : LinearIndependent (ZMod 2) fun i => HZ i
  /-- All generators commute: `H_Z H_Xᵀ = 0`. -/
  commute : HZ * HXᵀ = 0
  /-- Eq. (7): `O_Z H_Xᵀ = 0`. -/
  OZ_HX : OZ * HXᵀ = 0
  /-- Eq. (8): `O_X H_Zᵀ = 0`. -/
  OX_HZ : OX * HZᵀ = 0
  /-- Eq. (9): `O_X O_Zᵀ = I_k`. -/
  OX_OZ : OX * OZᵀ = 1
  /-- Eq. (5): `k = n − m_X − m_Z`. -/
  dim : k + mX + mZ = n

/-- The number of nonzero entries of row `i` of a binary matrix (the row weight). -/
def rowWt {m N : ℕ} (M : Matrix (Fin m) (Fin N) (ZMod 2)) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j => M i j ≠ 0).card

/-- The number of nonzero entries of column `j` of a binary matrix (the column weight). -/
def colWt {m N : ℕ} (M : Matrix (Fin m) (Fin N) (ZMod 2)) (j : Fin N) : ℕ :=
  (Finset.univ.filter fun i => M i j ≠ 0).card

/-- Sec. II B, p. 4: a CSS code is `(r, c)`-QLDPC if every row of `H_X` and of `H_Z` has weight at
most `r` and every column of `H_X` and of `H_Z` has weight at most `c`. -/
def CSSCode.IsQLDPC {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (r c : ℕ) : Prop :=
  (∀ i, rowWt C.HX i ≤ r) ∧ (∀ i, rowWt C.HZ i ≤ r) ∧
    (∀ j, colWt C.HX j ≤ c) ∧ (∀ j, colWt C.HZ j ≤ c)

/-- The weight `|P|` of a Pauli operator `P ∝ X(x) Z(z)`: the number of qubits `j` on which it acts
nontrivially, i.e. with `x_j ≠ 0` or `z_j ≠ 0` (Sec. II A, p. 3). -/
def pauliWt {N : ℕ} (x z : F2Vec N) : ℕ :=
  (Finset.univ.filter fun j => x j ≠ 0 ∨ z j ≠ 0).card

/-- Sec. II A, p. 3: the code distance `d = min{|L| : L ∈ N(S) \ (S·Z)}`. In the symplectic
encoding a Pauli `X(x) Z(z)` (any phase) lies in the normalizer `N(S)` of the CSS stabilizer group
iff it commutes with every generator, i.e. `H_Z xᵀ = 0` and `H_X zᵀ = 0`, and it lies in `S·Z`
iff `x` is in the row space of `H_X` and `z` in the row space of `H_Z`. The minimum is taken in `ℕ`
(`sInf`); the set is nonempty whenever `k ≥ 1`. -/
noncomputable def CSSCode.distance {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) : ℕ :=
  sInf {w : ℕ | ∃ x z : F2Vec n, C.HZ *ᵥ x = 0 ∧ C.HX *ᵥ z = 0 ∧
    ¬ ((∃ y : F2Vec mX, y ᵥ* C.HX = x) ∧ (∃ y' : F2Vec mZ, y' ᵥ* C.HZ = z)) ∧
    w = pauliWt x z}

/-- Eq. (16), p. 4: the minimum weight of a nontrivial logical Z operator,
`d_Z = min{wt(e) : e H_Xᵀ = 0, e O_Xᵀ ≠ 0}` (minimum in `ℕ`; the set is nonempty whenever
`k ≥ 1`). -/
noncomputable def CSSCode.dZ {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) : ℕ :=
  sInf {w : ℕ | ∃ e : F2Vec n, C.HX *ᵥ e = 0 ∧ C.OX *ᵥ e ≠ 0 ∧ w = wt e}

end CoherentZThreshold


