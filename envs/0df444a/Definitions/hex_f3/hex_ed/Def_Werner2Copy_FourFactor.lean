-- Prove2me | Definitions.hex_f3.hex_ed.Def_Werner2Copy_FourFactor
-- name    : Werner2Copy_FourFactor
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:09:46.057906+00:00
-- url     : https://prove2.me/theorems/f3ed74f4-c012-514b-8363-dfe0f39f772b
-- title:
--   The space $(\mathbb C^d)^{\otimes4}$, Schmidt rank across $12{:}34$, the flips $F^{(13)},F^{(24)}$ and $Q=\Pi_A^{(13)}\otimes\Pi_A^{(24)}$
-- statement:
--   Write $(\mathbb C^d)^{\otimes4}=(\mathbb C^d)^{\otimes2}_{12}\otimes(\mathbb C^d)^{\otimes2}_{34}$ with factors $1=A_1$, $2=A_2$, $3=B_1$, $4=B_2$; a vector is a function $\psi((i_1,i_2),(i_3,i_4))$. The **Schmidt rank** $\mathrm{SR}_{12:34}(\psi)$ is the rank of the $d^2\times d^2$ coefficient matrix $M_{(i_1,i_2),(i_3,i_4)}=\psi((i_1,i_2),(i_3,i_4))$. The flip $F^{(13)}$ exchanges the first and third factors, $(F^{(13)}\psi)((i_1,i_2),(i_3,i_4))=\psi((i_3,i_2),(i_1,i_4))$, and $F^{(24)}$ exchanges the second and fourth, $(F^{(24)}\psi)((i_1,i_2),(i_3,i_4))=\psi((i_1,i_4),(i_3,i_2))$. With $\Pi_A=(I-F)/2$,
--
--   $$
--   Q=\Pi_A^{(13)}\otimes\Pi_A^{(24)}=\tfrac14\,(I-F^{(13)})(I-F^{(24)}).
--   $$
--
--   The elementary tensor $x\otimes y$ of $x\in\mathbb C^m$, $y\in\mathbb C^n$ has coordinates $(x\otimes y)(p,q)=x_py_q$. For a subspace $H\subseteq\mathbb C^d\otimes\mathbb C^d$, $H(12)\otimes H(34)=\mathrm{span}\{x\otimes y:x,y\in H\}$; its symmetric subspace $H(12)\vee H(34)$ consists of its vectors fixed by $F^{(12:34)}=F^{(13)}F^{(24)}$.
--
--   **Formalization Note** $Q$ is the composition $\Pi_A^{(13)}\Pi_A^{(24)}$ of the two commuting projections acting on disjoint factor pairs, which is the tensor product of the paper.
-- source:
--   Fu, Gao, Park, A solution to 2-copy distillability of Werner states, arXiv:2607.21367v3, Section 2, pp. 3-4 and p. 6

import Mathlib

open Matrix
open scoped ComplexOrder

namespace Werner2Copy

/-!
# The four-factor space `(C^d)^{⊗4}`, Schmidt rank across `12:34`, the flips `F^(13)`, `F^(24)`
# and the projection `Q = Π_A^(13) ⊗ Π_A^(24)`

arXiv:2607.21367v3, Section 2, pp. 3-6. `(C^d)^{⊗4} = (C^d)^{⊗2}_{12} ⊗ (C^d)^{⊗2}_{34}` with factors
`1 = A1`, `2 = A2`, `3 = B1`, `4 = B2`. A vector is a function `ψ ((i1, i2), (i3, i4))`; the first
component is the `12` (= `A1A2`) part, the second the `34` (= `B1B2`) part. The Schmidt rank across
`12:34` is the rank of the `d² × d²` coefficient matrix `M_{(i1,i2),(i3,i4)} = ψ((i1,i2),(i3,i4))`.
The two copies are the factor pairs `(1,3)` and `(2,4)`: `F^(13)` swaps factors 1 and 3, `F^(24)`
swaps factors 2 and 4, `Π_A = (I − F)/2` is the antisymmetric projection of a pair, and
`Q = Π_A^(13) ⊗ Π_A^(24) = ¼(I − F^(13))(I − F^(24))`. For a subspace `H ⊆ C^d ⊗ C^d`,
`H(12) ⊗ H(34) = span{x ⊗ y : x, y ∈ H}`; its symmetric part `H(12) ∨ H(34)` is the set of its
vectors fixed by `F^(12:34) = F^(13) F^(24)` (p. 4). A vector of `C^m ⊗ C^n` is a function
`m × n → ℂ`, and `x ⊗ y` has coordinates `x i * y j`.
-/

/-- The elementary tensor `x ⊗ y ∈ C^m ⊗ C^n`, with coordinates `(x ⊗ y)(i, j) = x i * y j`. -/
def tensor {m n : Type*} (x : m → ℂ) (y : n → ℂ) : m × n → ℂ := fun p => x p.1 * y p.2

/-- Vectors of `(C^d)^{⊗4} = (C^d)^{⊗2}_{12} ⊗ (C^d)^{⊗2}_{34}`, indexed `((i1, i2), (i3, i4))`. -/
abbrev V4 (d : ℕ) := (Fin d × Fin d) × (Fin d × Fin d) → ℂ

/-- The coefficient matrix of `ψ` across the cut `12:34`, `M_{(i1,i2),(i3,i4)} = ψ((i1,i2),(i3,i4))`;
its rank is the Schmidt rank `SR_{12:34}(ψ)`. -/
def coeff1234 {d : ℕ} (ψ : V4 d) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun x y => ψ (x, y)

/-- `F^(13)`, the flip of the first and third `C^d` factors:
`(F^(13) ψ)((i1,i2),(i3,i4)) = ψ((i3,i2),(i1,i4))`. -/
def flip13 {d : ℕ} (ψ : V4 d) : V4 d := fun p => ψ ((p.2.1, p.1.2), (p.1.1, p.2.2))

/-- `F^(24)`, the flip of the second and fourth `C^d` factors:
`(F^(24) ψ)((i1,i2),(i3,i4)) = ψ((i1,i4),(i3,i2))`. -/
def flip24 {d : ℕ} (ψ : V4 d) : V4 d := fun p => ψ ((p.1.1, p.2.2), (p.2.1, p.1.2))

/-- `Π_A^(13) = (I − F^(13))/2`, the antisymmetric projection on factors 1, 3. -/
noncomputable def projA13 {d : ℕ} (ψ : V4 d) : V4 d := (1 / 2 : ℂ) • (ψ - flip13 ψ)

/-- `Π_A^(24) = (I − F^(24))/2`, the antisymmetric projection on factors 2, 4. -/
noncomputable def projA24 {d : ℕ} (ψ : V4 d) : V4 d := (1 / 2 : ℂ) • (ψ - flip24 ψ)

/-- `Q = Π_A^(13) ⊗ Π_A^(24) = Π_A^(13) Π_A^(24)` (the two factors act on disjoint tensor factors). -/
noncomputable def Qproj {d : ℕ} (ψ : V4 d) : V4 d := projA13 (projA24 ψ)

/-- `H(12) ⊗ H(34) = span{x ⊗ y : x, y ∈ H} ⊆ (C^d)^{⊗4}` for a subspace `H ⊆ C^d ⊗ C^d` (p. 4). -/
def tensorSpan {d : ℕ} (H : Submodule ℂ (Fin d × Fin d → ℂ)) : Submodule ℂ (V4 d) :=
  Submodule.span ℂ {φ | ∃ x ∈ H, ∃ y ∈ H, φ = tensor x y}

end Werner2Copy


