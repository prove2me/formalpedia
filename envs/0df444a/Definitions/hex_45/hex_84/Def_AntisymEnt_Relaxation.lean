-- Prove2me | Definitions.hex_45.hex_84.Def_AntisymEnt_Relaxation
-- name    : AntisymEnt_Relaxation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:11.71259+00:00
-- url     : https://prove2.me/theorems/45846bde-73aa-5bc3-bfbe-12b1f81847c1
-- title:
--   The relaxations of Section IV: the twirled states $\Omega$ of Lemma 8 and the linear programmes $\zeta_{n,d}$ (Eq. (14)) and $\zeta_n$ (Eq. (18))
-- statement:
--   * **Lemma 8.** $n$ blocks $A_iB_iA'_iB'_i$ (basis $\mathrm{Fin}\,n\to\mathrm{Fin}\,4\to\mathrm{Fin}\,d$). For weights $p$ on strings $y\in\{[1111],[22],[211]\}^n$, $\Omega=\sum_yp_y\rho_{y_1}\otimes\cdots\otimes\rho_{y_n}$ (Eq. (13)). The constraints: $p$ is a probability vector, symmetric under permuting positions, zero on strings with an odd number of $[211]$'s, zero on strings containing $[1111]$ when $d=3$, and $\Omega$ is separable across $A^nB^n:A'^nB'^n$. The objective is $\operatorname{Tr}\Omega(F_{A^n:A'^n}\otimes1_{B^nB'^n})$.
--   * **LPs.** $t^{\otimes n}\cdot p=\sum_y(\prod_it_{y_i})p_y$ and $(T^{\otimes n}p)_w=\sum_y(\prod_iT_{w_i,y_i})p_y$.
--   * **Eq. (14).** $t=(-1,\tfrac12,0)$, rows $\Psi,Q,\mathbb P$, columns $[1111],[22],[211]$, and $T_d=\begin{pmatrix}1&1&-1\\-\frac{2(d+1)}{d-2}&1&\frac2{d-2}\\1+\frac{4(d+1)}{d(d-2)}-\frac2{d(d-1)}&1-\frac2d-\frac2{d(d-1)}&1-\frac4{d(d-2)}+\frac2{d(d-1)}\end{pmatrix}$ (corrected third row, see Lemma 9). $\zeta_{n,d}=\sup\{t^{\otimes n}\cdot p:p\ge0,\ \mathbf 1\cdot p=1,\ T_d^{\otimes n}p\ge0\}$.
--   * **Eq. (18).** $t=(-1,\tfrac12)$, $T=\begin{pmatrix}-2&1\\1&1\end{pmatrix}$ (rows $Q,\mathbb P$, columns $[1111],[22]$). $\zeta_n=\sup\{t^{\otimes n}\cdot p:p\ge0,\ \mathbf 1\cdot p\le1,\ T^{\otimes n}p\ge0,\ p_y\text{ depends only on }|y|\}$, $|y|$ the number of $[1111]$'s.
--
--   **Formalization Note** Both feasible sets are nonempty (the indicator of $[22]^n$) and the objectives are at most $1$ on them, so the real `sSup` is the paper's maximum (the feasible sets are compact polytopes). The paper's "$-T^{\otimes n}p\le0$" is written $T^{\otimes n}p\ge0$.
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Lemma 8, p. 8; Lemma 9, p. 10; Corollary 11, p. 12

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_4e.hex_09.Def_AntisymEnt_Measures
import Definitions.hex_b4.hex_9f.Def_AntisymEnt_RepTheory

open Matrix
open scoped ComplexOrder

namespace AntisymEnt

/-!
# The relaxations of Section IV: the twirled states `Ω` (Lemma 8) and the linear programmes
# `ζ_{n,d}` (Eq. (14), Lemma 9) and `ζ_n` (Eq. (18), Corollary 11)

Christandl, Schuch, Winter, arXiv:0910.4151v5, pp. 8-13.

**Lemma 8.** `n` blocks `A_iB_iA'_iB'_i`, each `(ℂ^d)^{⊗4}` (basis `Fin 4 → Fin d`); the whole
system has basis `Fin n → Fin 4 → Fin d`. For a weight `p` on strings `y ∈ {[1111],[22],[211]}^n`,
`omegaOf d n p = Σ_y p_y ρ_{y_1} ⊗ ⋯ ⊗ ρ_{y_n}` (Eq. (13)). `flipAAp d n = F_{A^n:A'^n} ⊗ 1_{B^nB'^n}`
swaps `A_i` and `A'_i` in every block. `splitCut` regroups the basis as
`A^nB^n : A'^nB'^n`, and `IsSepCut Ω` says that `Ω` is separable across that cut. `Lemma8Feasible`
collects the constraints of (13): `p` is a probability vector, invariant under permuting the
positions, vanishing on strings with an odd number of `[211]`'s, and (for `d = 3`, where
`V_[1111] = 0` and `ρ_[1111]` does not exist) vanishing on strings containing `[1111]`; and `Ω`
is separable across `A^nB^n : A'^nB'^n`. The objective is `Tr Ω (F_{A^n:A'^n} ⊗ 1)`.

**Linear programmes.** For a finite label set `L`, a weight `p : (Fin n → L) → ℝ`, a vector
`t : L → ℝ` and a matrix `T : R → L → ℝ`, `lpObj t n p = t^{⊗n} · p = Σ_y (Πᵢ t_{yᵢ}) p_y` and
`lpCons T n p w = (T^{⊗n} p)_w = Σ_y (Πᵢ T[wᵢ, yᵢ]) p_y` (Kronecker powers index rows and columns
by strings).

* Eq. (14): labels `Diag` (columns `[1111], [22], [211]`), rows `Row` (`Ψ, Q, ℙ`),
  `t = (−1, ½, 0)` and the matrix `T_d` of Lemma 9 with the **corrected third row** (see
  Lemma 9): `T_d = [[1, 1, −1], [−2(d+1)/(d−2), 1, 2/(d−2)],
  [1 + 4(d+1)/(d(d−2)) − 2/(d(d−1)), 1 − 2/d − 2/(d(d−1)), 1 − 4/(d(d−2)) + 2/(d(d−1))]]`.
  `ζ_{n,d} = sup { t^{⊗n}·p : p ≥ 0, 1·p = 1, T_d^{⊗n} p ≥ 0 }`; the feasible set is a nonempty
  polytope (it contains the indicator of `[22]^n`) and the objective is at most `1` on it, so the
  supremum is the paper's maximum.
* Eq. (18): labels `Lab2` (`[1111], [22]`), rows `Row2` (`Q, ℙ`), `t = (−1, ½)`,
  `T = [[−2, 1], [1, 1]]`; `ζ_n = sup { t^{⊗n}·p : p ≥ 0, 1·p ≤ 1, T^{⊗n} p ≥ 0, p_y depends
  only on the number |y| of [1111]'s }` (nonempty, bounded by `1`; the supremum is a maximum).
-/

section Lemma8

/-- One block `ABA'B'` regrouped as `(AB, A'B')`. -/
def splitBlock (d : ℕ) : (Fin 4 → Fin d) ≃ (Fin 2 → Fin d) × (Fin 2 → Fin d) where
  toFun x := (![x 0, x 1], ![x 2, x 3])
  invFun q := ![q.1 0, q.1 1, q.2 0, q.2 1]
  left_inv x := by funext k; fin_cases k <;> rfl
  right_inv q := by
    rcases q with ⟨u, v⟩
    refine Prod.ext ?_ ?_ <;> funext k <;> fin_cases k <;> rfl

/-- `n` blocks regrouped across the cut `A^nB^n : A'^nB'^n`. -/
def splitCut (d n : ℕ) :
    (Fin n → Fin 4 → Fin d) ≃ (Fin n → Fin 2 → Fin d) × (Fin n → Fin 2 → Fin d) :=
  (Equiv.arrowCongr (Equiv.refl (Fin n)) (splitBlock d)).trans
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2 → Fin d) (fun _ => Fin 2 → Fin d))

/-- `Ω` is separable across `A^nB^n : A'^nB'^n`. -/
def IsSepCut {d n : ℕ} (Ω : Matrix (Fin n → Fin 4 → Fin d) (Fin n → Fin 4 → Fin d) ℂ) : Prop :=
  Matrix.reindex (splitCut d n) (splitCut d n) Ω ∈
    sepStates (Fin n → Fin 2 → Fin d) (Fin n → Fin 2 → Fin d)

/-- Eq. (13): `Ω = Σ_y p_y ρ_{y_1} ⊗ ⋯ ⊗ ρ_{y_n}`. -/
noncomputable def omegaOf (d n : ℕ) (p : (Fin n → Diag) → ℝ) :
    Matrix (Fin n → Fin 4 → Fin d) (Fin n → Fin 4 → Fin d) ℂ :=
  ∑ y : Fin n → Diag, (p y : ℂ) • kronProd (fun i => rhoY d (y i))

/-- `F_{A^n:A'^n} ⊗ 1_{B^nB'^n}`: the swap `(13)` of `A_i` and `A'_i` in every block. -/
def flipAAp (d n : ℕ) : Matrix (Fin n → Fin 4 → Fin d) (Fin n → Fin 4 → Fin d) ℂ :=
  kronPow (tp 0 2 : Matrix (Fin 4 → Fin d) (Fin 4 → Fin d) ℂ) n

/-- The number of positions of `y` carrying the label `[211]`. -/
def count211 {n : ℕ} (y : Fin n → Diag) : ℕ :=
  (Finset.univ.filter (fun i => y i = Diag.d211)).card

/-- The constraints of Lemma 8 on the weights `p` of Eq. (13). -/
def Lemma8Feasible (d n : ℕ) (p : (Fin n → Diag) → ℝ) : Prop :=
  (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1 ∧
    (∀ (π : Equiv.Perm (Fin n)) (y : Fin n → Diag), p (y ∘ π) = p y) ∧
    (∀ y, Odd (count211 y) → p y = 0) ∧
    (d = 3 → ∀ y, (∃ i, y i = Diag.d1111) → p y = 0) ∧
    IsSepCut (omegaOf d n p)

/-- The objective of Eq. (12): `Tr Ω (F_{A^n:A'^n} ⊗ 1_{B^nB'^n})`. -/
noncomputable def lemma8Value (d n : ℕ) (p : (Fin n → Diag) → ℝ) : ℝ :=
  (omegaOf d n p * flipAAp d n).trace.re

end Lemma8

section LP

/-- The objective `t^{⊗n} · p`. -/
def lpObj {L : Type*} [Fintype L] (t : L → ℝ) (n : ℕ) (p : (Fin n → L) → ℝ) : ℝ :=
  ∑ y : Fin n → L, (∏ i, t (y i)) * p y

/-- The constraint row `(T^{⊗n} p)_w`. -/
def lpCons {L R : Type*} [Fintype L] (T : R → L → ℝ) (n : ℕ) (p : (Fin n → L) → ℝ)
    (w : Fin n → R) : ℝ :=
  ∑ y : Fin n → L, (∏ i, T (w i) (y i)) * p y

/-- The rows `Ψ, Q, ℙ` of `T_d`. -/
inductive Row
  | psi
  | q
  | pp
  deriving DecidableEq

instance : Fintype Row :=
  ⟨{.psi, .q, .pp}, by intro x; cases x <;> simp⟩

/-- `t = (t_[1111], t_[22], t_[211]) = (−1, ½, 0)` (Lemma 9, Lemma 16). -/
noncomputable def tVec : Diag → ℝ
  | .d1111 => -1
  | .d22 => 1 / 2
  | .d211 => 0

/-- The matrix `T_d` of Lemma 9 (rows `Ψ, Q, ℙ`; columns `[1111], [22], [211]`), with the
corrected third row. -/
noncomputable def Tmat (d : ℕ) : Row → Diag → ℝ
  | .psi, .d1111 => 1
  | .psi, .d22 => 1
  | .psi, .d211 => -1
  | .q, .d1111 => -(2 * ((d : ℝ) + 1)) / ((d : ℝ) - 2)
  | .q, .d22 => 1
  | .q, .d211 => 2 / ((d : ℝ) - 2)
  | .pp, .d1111 => 1 + 4 * ((d : ℝ) + 1) / ((d : ℝ) * ((d : ℝ) - 2)) - 2 / ((d : ℝ) * ((d : ℝ) - 1))
  | .pp, .d22 => 1 - 2 / (d : ℝ) - 2 / ((d : ℝ) * ((d : ℝ) - 1))
  | .pp, .d211 => 1 - 4 / ((d : ℝ) * ((d : ℝ) - 2)) + 2 / ((d : ℝ) * ((d : ℝ) - 1))

/-- Feasibility for the LP (14): `p ≥ 0`, `1·p = 1`, `T_d^{⊗n} p ≥ 0`. -/
def ZetaNDFeasible (d n : ℕ) (p : (Fin n → Diag) → ℝ) : Prop :=
  (∀ y, 0 ≤ p y) ∧ ∑ y, p y = 1 ∧ ∀ w : Fin n → Row, 0 ≤ lpCons (Tmat d) n p w

/-- `ζ_{n,d}`, Eq. (14). -/
noncomputable def zetaND (n d : ℕ) : ℝ :=
  sSup (lpObj tVec n '' {p | ZetaNDFeasible d n p})

/-- The two labels `[1111], [22]` of Eq. (18). -/
inductive Lab2
  | a1111
  | a22
  deriving DecidableEq

instance : Fintype Lab2 :=
  ⟨{.a1111, .a22}, by intro x; cases x <;> simp⟩

/-- The two rows `Q, ℙ` of `T` in Eq. (18). -/
inductive Row2
  | q
  | pp
  deriving DecidableEq

instance : Fintype Row2 :=
  ⟨{.q, .pp}, by intro x; cases x <;> simp⟩

/-- `t = (−1, ½)` (p. 12). -/
noncomputable def tVec2 : Lab2 → ℝ
  | .a1111 => -1
  | .a22 => 1 / 2

/-- `T = [[−2, 1], [1, 1]]` (p. 12; rows `Q, ℙ`, columns `[1111], [22]`). -/
def Tmat2 : Row2 → Lab2 → ℝ
  | .q, .a1111 => -2
  | .q, .a22 => 1
  | .pp, .a1111 => 1
  | .pp, .a22 => 1

/-- `|y|`, the number of `[1111]`'s in `y`. -/
def count1111 {n : ℕ} (y : Fin n → Lab2) : ℕ :=
  (Finset.univ.filter (fun i => y i = Lab2.a1111)).card

/-- Feasibility for the LP (18): `p ≥ 0`, `1·p ≤ 1`, `−T^{⊗n} p ≤ 0`, and `p_y` depends only on
`|y|`. -/
def ZetaNFeasible (n : ℕ) (p : (Fin n → Lab2) → ℝ) : Prop :=
  (∀ y, 0 ≤ p y) ∧ ∑ y, p y ≤ 1 ∧ (∀ w : Fin n → Row2, 0 ≤ lpCons Tmat2 n p w) ∧
    ∀ y y' : Fin n → Lab2, count1111 y = count1111 y' → p y = p y'

/-- `ζ_n`, Eq. (18). -/
noncomputable def zetaN (n : ℕ) : ℝ :=
  sSup (lpObj tVec2 n '' {p | ZetaNFeasible n p})

end LP

end AntisymEnt


