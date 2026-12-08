-- Prove2me | Definitions.hex_1c.hex_88.Def_ConstructiveMOE_Sanov
-- name    : ConstructiveMOE_Sanov
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:29:08.552896+00:00
-- url     : https://prove2.me/theorems/1c88b29b-7072-59e4-9458-1c4eb1dffc0d
-- title:
--   Sanov matrices $P,Q$, generators $a_j=P^jQP^{-j}$, the modulus $M=(16k^2)^{4m}$, $G=SL_2(\mathbb Z/M\mathbb Z)$ and the permutation unitaries $U_j|g\rangle=|a_jg\rangle$ (3.1)–(3.5)
-- statement:
--   $P=\begin{pmatrix}1&2\\0&1\end{pmatrix}$, $Q=\begin{pmatrix}1&0\\2&1\end{pmatrix}\in SL_2(\mathbb Z)$ (3.1), and $a_j:=P^jQP^{-j}$ (3.2) for $j=1,\dots,k$. With $M:=(16k^2)^{4m}$ (3.5) and $G=SL_2(\mathbb Z/M\mathbb Z)$, the $a_j$ reduced modulo $M$ lie in $G$, and
--   $$U_j|g\rangle:=|a_jg\rangle\qquad(g\in G)\qquad(3.3)$$
--   is the $d\times d$ permutation matrix of left multiplication by $a_j$, $d=|G|$; in general $\lambda_G(g)|h\rangle=|gh\rangle$.
--
--   **Formalization Note** The generators are indexed by `i : Fin k` with $j=i+1$. The construction is defined for every $k\ge1$ and $m$ (so $M\ge1$ and $\mathbb Z/M\mathbb Z$ is finite); the paper's choices $k=2^s$, $s\ge1$, $m\ge1$ are hypotheses of the theorems. $U_j$ has entry $1$ at $(x,y)$ iff $x=a_jy$.
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Section 3.1, p. 6, (3.1)–(3.5)

import Mathlib

open Matrix
open scoped MatrixGroups

/-!
# The Sanov generators `a_j`, the finite groups `SL₂(Z/MZ)` and the unitaries `U_j`

Shou–Gorshkov, arXiv:2609.23946v2, Section 3.1, p. 6, (3.1)–(3.5).

* `P = [[1, 2], [0, 1]]`, `Q = [[1, 0], [2, 1]] ∈ SL₂(Z)` (3.1), and
  `a_j := P^j Q P^{−j} = [[1 + 4j, −8j²], [2, 1 − 4j]]` (3.2), for `j = 1, …, k`.
* `M := (16k²)^{4m}` (3.5) (`= 2^n`, `n = 16m + 8m log₂ k`, when `k` is a power of two), and the
  group `G = SL₂(Z/MZ)`; `a_j` reduced modulo `M` lies in `G`.
* `U_j |g⟩ := |a_j g⟩` (3.3): the `d × d` permutation matrix of left multiplication by `a_j` on
  `ℓ²(G) ≅ C^G` (the left-regular representation `λ_G(a_j)`), `d = |G|` (3.4). In general
  `λ_G(g)|h⟩ = |gh⟩` for a finite group `G` (p. 6).
The generators are indexed by `Fin k`, the index `i` standing for `j = i + 1` (the paper's
`j = 1, …, k`). The construction is defined for every `k ≥ 1` (`NeZero k`, which makes `M ≥ 1` and
`Z/MZ` finite) and every `m`; the paper's standing choices (`k = 2^s`, `s ≥ 1`, `m ≥ 1`) are
hypotheses of the theorems.
-/

namespace ConstructiveMOE

noncomputable section

/-- `P = [[1, 2], [0, 1]] ∈ SL₂(Z)` (3.1). -/
def sanovP : SL(2, ℤ) := ⟨!![1, 2; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- `Q = [[1, 0], [2, 1]] ∈ SL₂(Z)` (3.1). -/
def sanovQ : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two]⟩

/-- `a_j := P^j Q P^{−j}` (3.2), `j ∈ Z`. -/
def aGen (j : ℤ) : SL(2, ℤ) := sanovP ^ j * sanovQ * sanovP ^ (-j)

/-- The modulus `M := (16k²)^{4m}` (3.5). -/
def modulus (k m : ℕ) : ℕ := (16 * k ^ 2) ^ (4 * m)

instance modulus_neZero (k m : ℕ) [NeZero k] : NeZero (modulus k m) :=
  ⟨by unfold modulus; exact pow_ne_zero _ (by have := NeZero.ne k; positivity)⟩

/-- The finite group `G = SL₂(Z/MZ)`, `M = (16k²)^{4m}` (Section 3.1). -/
abbrev SLmod (k m : ℕ) := SL(2, ZMod (modulus k m))

/-- `a_j` reduced modulo `M`, as an element of `G = SL₂(Z/MZ)`, for `j = i + 1`, `i : Fin k`
((3.2), (3.3)). -/
def aMod (k m : ℕ) (i : Fin k) : SLmod k m :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (modulus k m))) (aGen ((i : ℕ) + 1 : ℤ))

/-- The left-regular representation of a finite group as permutation matrices,
`λ_G(g)|h⟩ = |gh⟩` (p. 6): the `(x, y)` entry is `1` if `x = g y` and `0` otherwise. -/
def lamG {Γ : Type*} [Group Γ] [DecidableEq Γ] (g : Γ) : Matrix Γ Γ ℂ :=
  Matrix.of fun x y => if x = g * y then 1 else 0

/-- The unitaries `U_j|g⟩ := |a_j g⟩` on `ℓ²(G)`, `G = SL₂(Z/MZ)` (3.3); `i : Fin k` is `j = i + 1`. -/
def Ugen (k m : ℕ) [NeZero k] (i : Fin k) : Matrix (SLmod k m) (SLmod k m) ℂ :=
  lamG (aMod k m i)

end

end ConstructiveMOE


