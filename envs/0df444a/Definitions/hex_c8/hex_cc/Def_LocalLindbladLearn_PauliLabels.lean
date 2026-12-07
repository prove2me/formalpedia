-- Prove2me | Definitions.hex_c8.hex_cc.Def_LocalLindbladLearn_PauliLabels
-- name    : LocalLindbladLearn_PauliLabels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:16.780002+00:00
-- url     : https://prove2.me/theorems/c8cc9d0f-1fc8-5da4-80fd-d66ffc911807
-- title:
--   Pauli labels, $\oplus$, symplectic product, phases $\xi_{ab}$, $\mathcal P_{n,k}$, $\Gamma_k$, $\mathcal T_k$
-- statement:
--   This module fixes the Pauli-label calculus of the paper (Definitions 2.2–2.5, pp. 12–13; the display after Definition 2.6, p. 13; Eq. (3), p. 14; Eq. (7), p. 15).
--
--   An $n$-qubit Pauli label $a$ is a word in the letters $I,X,Y,Z$ (the published `Pauli n`), with operator $P_a=\bigotimes_i (P_a)_i$, support $\mathrm{supp}(a)=\{i:(P_a)_i\neq I\}$ and weight $\mathrm{wt}(a)=|\mathrm{supp}(a)|$. Each letter carries the binary label $(z,x)$ of Definition 2.2, $I=(0,0)$, $X=(0,1)$, $Y=(1,1)$, $Z=(1,0)$, so that $P_{(z,x)}=(-i)^{z\cdot x}Z^zX^x$. The module defines:
--
--   1. the label sum $a\oplus b$ (addition of binary labels mod 2) and the symplectic product $\langle a,b\rangle_s=z\cdot x'+x\cdot z' \pmod 2$;
--   2. the restriction $a|_S$ (letters outside $S$ replaced by $I$) and the labels $\mathbb F_2^{2S}$ supported in $S$;
--   3. the phase $\xi_{ab}\in\{\pm1,\pm i\}$ with $P_aP_b=\xi_{ab}P_{a\oplus b}$, written as $\xi_{ab}=2^{-n}\operatorname{tr}(P_{a\oplus b}P_aP_b)$;
--   4. the joint support $\mathrm{supp}(a,b)=\mathrm{supp}(a)\cup\mathrm{supp}(b)$ and weight $\mathrm{wt}(a,b)$;
--   5. the index sets
--   $$\mathcal P_{n,k}=\{a:1\le \mathrm{wt}(a)\le k\},\quad \Gamma_k=\{(b,c):b\neq0,\ c\neq0,\ 1\le\mathrm{wt}(b,c)\le k\},\quad \mathcal T_k=\{(v,w):\mathrm{wt}(v,w)\le k\}.$$
--
--   These are the index sets of the Hamiltonian coefficients, the dissipative coefficients and the estimated PTM entries throughout the mission.
--
--   **Formalization Note** Labels are the published `LindbladTolerant.Testing.Pauli n = Fin n → Fin 4` (`0 = I, 1 = X, 2 = Y, 3 = Z`) rather than vectors in $\mathbb F_2^{2n}$; the two label sets index the same Hermitian operators ($(-i)ZX=Y$), and $\oplus$, $\langle\cdot,\cdot\rangle_s$ are computed letterwise from the binary labels. The trace formula for $\xi_{ab}$ returns exactly the scalar of $P_aP_b=\xi_{ab}P_{a\oplus b}$ because $P_{a\oplus b}^2=I$.
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Definitions 2.2–2.5, pp. 12–13 (PDF 14–15); display after Definition 2.6, p. 13 (PDF 15); Eq. (3), p. 14 (PDF 16); Eq. (7), p. 15 (PDF 17)

import Mathlib
import Definitions.hex_1e.hex_69.Def_LindbladTolerant_Testing_lindblad_model

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix

/-!
# Pauli labels, supports, local index sets, symplectic product and phases

Arad, Chen, Guo, Rebentrost, Yu, *Near-Optimal Learning of Local Lindbladians*,
arXiv:2606.20535v3, Definitions 2.2–2.5 (pp. 12–13, PDF 14–15), the display after
Definition 2.6 (p. 13, PDF 15), Eq. (3) (p. 14, PDF 16) and Eq. (7) (p. 15, PDF 17).

Pauli labels are the published `LindbladTolerant.Testing.Pauli n = Fin n → Fin 4` with letters
`0 = I, 1 = X, 2 = Y, 3 = Z`; `pauliMatrix a` is the operator `P_a`, `support a` is `supp(a)` and
`weight a` is `wt(a)`.
-/

noncomputable section

namespace LocalLindbladLearn

open LindbladTolerant.Testing

/-- The `z`-bit of a Pauli letter in the binary representation of Definition 2.2 (p. 12):
`I ↦ 0, X ↦ 0, Y ↦ 1, Z ↦ 1`. -/
def zBit (p : Fin 4) : ZMod 2 := if p = 2 ∨ p = 3 then 1 else 0

/-- The `x`-bit of a Pauli letter (Definition 2.2): `I ↦ 0, X ↦ 1, Y ↦ 1, Z ↦ 0`. -/
def xBit (p : Fin 4) : ZMod 2 := if p = 1 ∨ p = 2 then 1 else 0

/-- The Pauli letter with binary label `(z, x)`: `(0,0) = I, (0,1) = X, (1,1) = Y, (1,0) = Z`
(Definition 2.2: `P_(z,x) = (−i)^{zx} Z^z X^x`, and `(−i)ZX = Y`). -/
def ofBits (z x : ZMod 2) : Fin 4 :=
  if z = 0 then (if x = 0 then 0 else 1) else (if x = 0 then 3 else 2)

/-- The label sum `a ⊕ b` (addition of binary labels modulo two), letterwise. -/
def pxor {n : ℕ} (a b : Pauli n) : Pauli n :=
  fun i => ofBits (zBit (a i) + zBit (b i)) (xBit (a i) + xBit (b i))

/-- The symplectic inner product `⟨a, b⟩_s = z·x' + x·z' (mod 2)` (Definition 2.5, p. 12). -/
def symp {n : ℕ} (a b : Pauli n) : ZMod 2 :=
  ∑ i, (zBit (a i) * xBit (b i) + xBit (a i) * zBit (b i))

/-- The sign `(−1)^z` of an element `z ∈ 𝔽₂`. -/
def sgn (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

/-- The restriction `a|_S` (Definition 2.4, p. 12): the letters outside `S` are replaced by the
identity. -/
def restrict {n : ℕ} (a : Pauli n) (S : Finset (Fin n)) : Pauli n :=
  fun i => if i ∈ S then a i else 0

/-- The phase `ξ_ab ∈ {±1, ±i}` of `P_a P_b = ξ_ab P_{a⊕b}` (display after Definition 2.6,
p. 13), written as `ξ_ab = 2^{−n} tr(P_{a⊕b} P_a P_b)`.

**Formalization Note** Since `P_{a⊕b}` is a Hermitian unitary with `P_{a⊕b}² = I` and
`tr I = 2ⁿ`, the trace formula returns exactly the scalar `ξ_ab` of the paper. -/
def xi {n : ℕ} (a b : Pauli n) : ℂ :=
  (pauliMatrix (pxor a b) * (pauliMatrix a * pauliMatrix b)).trace / (2 ^ n : ℂ)

/-- The joint support `supp(a, b) = supp(a) ∪ supp(b)` of a pair of labels (Definition 2.3). -/
def pairSupport {n : ℕ} (a b : Pauli n) : Finset (Fin n) := support a ∪ support b

/-- The joint weight `wt(a, b) = |supp(a) ∪ supp(b)|` (Definition 2.3). -/
def pairWeight {n : ℕ} (a b : Pauli n) : ℕ := (pairSupport a b).card

/-- `𝒫_{n,k} = {a : 1 ≤ wt(a) ≤ k}`, the non-identity `k`-local Pauli labels (Definition 2.4). -/
def Pnk (n k : ℕ) : Finset (Pauli n) :=
  Finset.univ.filter (fun a : Pauli n => 1 ≤ weight a ∧ weight a ≤ k)

/-- `Γ_k = {(b, c) : b ≠ 0, c ≠ 0, 1 ≤ wt(b, c) ≤ k}`, the dissipative index set (Eq. (3),
p. 14). -/
def Gammak (n k : ℕ) : Finset (Pauli n × Pauli n) :=
  Finset.univ.filter (fun p : Pauli n × Pauli n =>
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 1 ≤ pairWeight p.1 p.2 ∧ pairWeight p.1 p.2 ≤ k)

/-- `𝒯_k = {(v, w) : wt(v, w) ≤ k}`, the target PTM index set (Eq. (7), p. 15); the identity is
allowed in either slot. -/
def Tk (n k : ℕ) : Finset (Pauli n × Pauli n) :=
  Finset.univ.filter (fun p : Pauli n × Pauli n => pairWeight p.1 p.2 ≤ k)

/-- `𝔽₂^{2S}`: the labels supported in the qubit set `S` (Definition 2.4). -/
def localLabels {n : ℕ} (S : Finset (Fin n)) : Finset (Pauli n) :=
  Finset.univ.filter (fun a : Pauli n => support a ⊆ S)

end LocalLindbladLearn


