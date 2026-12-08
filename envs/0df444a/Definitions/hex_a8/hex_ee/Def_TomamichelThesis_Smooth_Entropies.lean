-- Prove2me | Definitions.hex_a8.hex_ee.Def_TomamichelThesis_Smooth_Entropies
-- name    : TomamichelThesis_Smooth_Entropies
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T15:22:23.681329+00:00
-- url     : https://prove2.me/theorems/a8ee8ff0-9270-53f6-b3c1-e07166b8d7c2
-- title:
--   The ε-ball, the smooth min- and max-entropies, the projector Π_XX′ and the regroupings of systems used in Chapter 5
-- statement:
--   Logarithms are binary. For an operator $\rho_{AB}$ on $\mathcal H_A\otimes\mathcal H_B$:
--
--   * **Min- and max-entropy** (Definitions 4.1, 4.2, pp. 58, 60): the shared `TomamichelThesis.MinMax.Hmin` and `TomamichelThesis.MinMax.Hmax`, $H_{\min}(A|B)_\rho=\sup\{\lambda\in\mathbb R:\exists\sigma_B\in\mathcal S_\le(\mathcal H_B),\ \rho_{AB}\le2^{-\lambda}1_A\otimes\sigma_B\}$ and $H_{\max}(A|B)_\rho=\log\sup_{\sigma_B\in\mathcal S_\le(\mathcal H_B)}\|\sqrt{\rho_{AB}}\sqrt{1_A\otimes\sigma_B}\|_1^2$; they are not redefined here.
--   * **ε-ball** (Definition 5.1, p. 73): $B^\varepsilon(\rho)=\{\tau\in\mathcal S_\le(\mathcal H):P(\tau,\rho)\le\varepsilon\}$ (the thesis defines it for $0\le\varepsilon<\sqrt{\operatorname{tr}\rho}$; every theorem using it carries that hypothesis).
--   * **Smooth entropies** (Definition 5.2, p. 74, with the printed inner $H^\varepsilon$ read as the non-smooth entropy): $H^\varepsilon_{\min}(A|B)_\rho=\sup_{\tilde\rho\in B^\varepsilon(\rho_{AB})}H_{\min}(A|B)_{\tilde\rho}$ and $H^\varepsilon_{\max}(A|B)_\rho=\inf_{\tilde\rho\in B^\varepsilon(\rho_{AB})}H_{\max}(A|B)_{\tilde\rho}$ (the maximum and minimum over the compact ball).
--   * For an operator on $\mathcal H_A\otimes\mathcal H_B\otimes\mathcal H_C$ grouped as $(AB)C$: `assocABC ρ` is the same operator grouped as $A(BC)$, and `margBC ρ` $=\rho_{BC}=\operatorname{tr}_A\rho_{ABC}$.
--   * **Projector** (Eq. (5.6), p. 81): $\Pi_{XX'}=\sum_x|x\rangle\langle x|_X\otimes|x\rangle\langle x|_{X'}$ (tensored with $1_A\otimes1_B$) on $\mathcal H_X\otimes\mathcal H_A\otimes\mathcal H_{X'}\otimes\mathcal H_B$ grouped as $(XA)(X'B)$, with $\mathcal H_X\cong\mathcal H_{X'}$ sharing the basis $\{|x\rangle\}$; `moveX ρ` regroups such an operator as $A(XX'B)$.
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Definition 4.1 (p. 58), Definition 4.2 (p. 60), Definition 5.1 (p. 73), Definition 5.2 (p. 74), Eq. (5.6) (p. 81)

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_9d.hex_1f.Def_TomamichelThesis_Smooth_Operators
import Definitions.hex_eb.hex_e4.Def_TomamichelThesis_MinMax_Entropies

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.Smooth

/-!
# The ε-ball, the smooth entropies, the projector `Π_{XX′}` and the regroupings of systems used
in Chapter 5

M. Tomamichel, *A Framework for Non-Asymptotic Quantum Information Theory*, arXiv:1203.2142v2,
Definition 5.1 (p. 73), Definition 5.2 (p. 74), Eq. (5.6) (p. 81). The conditional min- and
max-entropies `H_min`, `H_max` (Definitions 4.1, 4.2) are the shared `TomamichelThesis.MinMax.Hmin`
and `TomamichelThesis.MinMax.Hmax`. Logarithms are binary (`Real.logb 2`, Table 3, p. 6). A
bipartite operator on
`H_A ⊗ H_B` is indexed by `a × b`; the first factor is the system whose entropy is taken and the
second the conditioning system.
-/

/-- **Definition 5.1** (p. 73): the ε-ball `B^ε(H; ρ) = {τ ∈ S≤(H) : P(τ, ρ) ≤ ε}` around
`ρ ∈ S≤(H)`. The thesis defines it for `0 ≤ ε < √tr ρ`; every statement using it carries that
condition. -/
def epsBall {n : Type} [Fintype n] [DecidableEq n] (ε : ℝ) (ρ : Matrix n n ℂ) :
    Set (Matrix n n ℂ) :=
  {τ | TomamichelThesis.MinMax.IsSubnormalized τ ∧ purifiedDist τ ρ ≤ ε}

/-- **Definition 5.2** (p. 74, with the printed inner `H^ε_min` read as the non-smooth `H_min`):
the ε-smooth min-entropy `H^ε_min(A|B)_ρ = max_{ρ̃ ∈ B^ε(ρ_AB)} H_min(A|B)_ρ̃`. The maximum over
the compact ball is written as a supremum. -/
noncomputable def smoothHmin {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (ε : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  sSup (TomamichelThesis.MinMax.Hmin '' epsBall ε ρ)

/-- **Definition 5.2** (p. 74, with the printed inner `H^ε_max` read as the non-smooth `H_max`):
the ε-smooth max-entropy `H^ε_max(A|B)_ρ = min_{ρ̃ ∈ B^ε(ρ_AB)} H_max(A|B)_ρ̃`. The minimum over
the compact ball is written as an infimum. -/
noncomputable def smoothHmax {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (ε : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  sInf (TomamichelThesis.MinMax.Hmax '' epsBall ε ρ)

/-- `ρ_{A|BC}`: an operator on `H_A ⊗ H_B ⊗ H_C` given with the grouping `(AB)C`
(index `(a × b) × c`), regrouped as `A(BC)` (index `a × (b × c)`). -/
def assocABC {a b c : Type} (ρ : Matrix ((a × b) × c) ((a × b) × c) ℂ) :
    Matrix (a × (b × c)) (a × (b × c)) ℂ :=
  ρ.submatrix (Equiv.prodAssoc a b c).symm (Equiv.prodAssoc a b c).symm

/-- The marginal `ρ_BC = tr_A ρ_ABC` of an operator on `H_A ⊗ H_B ⊗ H_C` given with the grouping
`(AB)C`, as an operator on `H_B ⊗ H_C` (index `b × c`). -/
def margBC {a b c : Type} [Fintype a] (ρ : Matrix ((a × b) × c) ((a × b) × c) ℂ) :
    Matrix (b × c) (b × c) ℂ :=
  WildeQIT.partialTraceLeft (assocABC ρ)

/-- **Eq. (5.6)** (p. 81): the projector `Π_{XX′} = ∑_x |x⟩⟨x|_X ⊗ |x⟩⟨x|_{X′}` (tensored with the
identity on `A` and `B`), on `H_X ⊗ H_A ⊗ H_{X′} ⊗ H_B` grouped as `(XA)(X′B)` (index
`(x × a) × (x × b)`); `H_X ≅ H_{X′}` with the same basis `{|x⟩}`. Its diagonal entry at
`((x, α), (x′, β))` is `1` if `x = x′` and `0` otherwise. -/
def coherentProj (x a b : Type) [Fintype x] [Fintype a] [Fintype b] [DecidableEq x]
    [DecidableEq a] [DecidableEq b] : Matrix ((x × a) × (x × b)) ((x × a) × (x × b)) ℂ :=
  Matrix.diagonal fun p => if p.1.1 = p.2.1 then 1 else 0

/-- An operator on `H_X ⊗ H_A ⊗ H_{X′} ⊗ H_B` given with the grouping `(XA)(X′B)` (index
`(x × a) × (x × b)`), regrouped as `A(XX′B)` (index `a × (x × (x × b))`), so that `H_min(A|XX′B)`
and `H_max(A|XX′B)` are the entropies of the regrouped operator. -/
def moveX {x a b : Type} (ρ : Matrix ((x × a) × (x × b)) ((x × a) × (x × b)) ℂ) :
    Matrix (a × (x × (x × b))) (a × (x × (x × b))) ℂ :=
  ρ.submatrix (fun p => ((p.2.1, p.1), p.2.2)) (fun p => ((p.2.1, p.1), p.2.2))

end TomamichelThesis.Smooth


