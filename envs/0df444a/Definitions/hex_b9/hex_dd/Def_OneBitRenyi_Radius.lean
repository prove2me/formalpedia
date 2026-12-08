-- Prove2me | Definitions.hex_b9.hex_dd.Def_OneBitRenyi_Radius
-- name    : OneBitRenyi_Radius
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:06.264363+00:00
-- url     : https://prove2.me/theorems/b9dded59-52a2-5177-adcb-00ca40740a63
-- title:
--   The quadratic radius $\Gamma_K(W)$ and the branch Gram matrix $G_x$ (Eqs. (17), (19))
-- statement:
--   For $W=(W_i)_{i\in\iota}$ in $M_m(\mathbb C)$, $K=|\iota|$, a matrix $A\in M_K(\mathbb C)$ is admissible if $A=A^*$, $\mathrm{Tr}A=0$ and $\|A\|_{HS}=1$. Then
--
--   $$
--   Q_W(A)=\sum_{i,j}a_{ij}W_i^*W_j,\qquad \Gamma_K(W)=\sup_{A\text{ admissible}}\|Q_W(A)\| ,
--   $$
--
--   and $[G_x]_{ij}=\langle W_jx,W_ix\rangle$ with the inner product conjugate-linear in the first argument.
--
--   **Formalization Note** `GammaK` is `sSup` of the image of the admissible set; that set is bounded, so this is the supremum. It is empty only for $K\le1$.
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Section 4.1, p. 10, Eqs. (17)–(19)

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi

open Matrix
open scoped ComplexOrder

/-!
# The quadratic radius `Γ_K(W)` and the branch Gram matrix `G_x`

arXiv:2609.18747v1, Section 4.1, p. 10, Eqs. (17)–(19). For `W = (W_i)_{i ∈ ι}`, `K = |ι|`,
`Q_W(A) = Σ_{i,j} a_ij W_i* W_j` and
`Γ_K(W) = sup {‖Q_W(A)‖ : A = A* ∈ M_K(C), Tr A = 0, ‖A‖_HS = 1}` (operator norm).
The admissible set is bounded (`‖Q_W(A)‖ ≤ Σ |a_ij| ‖W_i‖ ‖W_j‖`), so `sSup` is the supremum; it is
empty only for `K ≤ 1`, where the paper's supremum is over an empty set as well.
`[G_x]_ij = ⟨W_j x, W_i x⟩` with the inner product conjugate-linear in the first argument (Eq. (19)).
-/

namespace OneBitRenyi

noncomputable section

/-- The admissible coefficient matrices of (17): `A = A*`, `Tr A = 0`, `‖A‖_HS = 1`. -/
def Admissible {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : Prop :=
  A.IsHermitian ∧ A.trace = 0 ∧ hsNorm A = 1

/-- `Q_W(A) = Σ_{i,j} a_ij W_i^* W_j` (Eq. (17)). -/
def QW {ι n : Type*} [Fintype ι] [Fintype n] (W : ι → Matrix n n ℂ) (A : Matrix ι ι ℂ) :
    Matrix n n ℂ :=
  ∑ i, ∑ j, A i j • ((W i)ᴴ * W j)

/-- The quadratic radius `Γ_K(W) = sup_{A admissible} ‖Q_W(A)‖` (Eq. (17)). -/
def GammaK {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n] (W : ι → Matrix n n ℂ) : ℝ :=
  sSup ((fun A => opNorm (QW W A)) '' {A : Matrix ι ι ℂ | Admissible A})

/-- The branch Gram matrix `[G_x]_ij = ⟨W_j x, W_i x⟩` (Eq. (19)). -/
def gram {ι n : Type*} [Fintype n] (W : ι → Matrix n n ℂ) (x : n → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => star (W j *ᵥ x) ⬝ᵥ (W i *ᵥ x)

end

end OneBitRenyi


