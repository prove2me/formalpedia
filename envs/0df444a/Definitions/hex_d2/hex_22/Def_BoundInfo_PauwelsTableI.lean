-- Prove2me | Definitions.hex_d2.hex_22.Def_BoundInfo_PauwelsTableI
-- name    : BoundInfo_PauwelsTableI
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T04:20:56.725542+00:00
-- url     : https://prove2.me/theorems/d222eafb-789d-5269-a7ed-9373884d5cf6
-- title:
--   The Table I source, its latent bit $L$, the decoupler $J$, the slices $A,B$, and the Appendix G family
-- statement:
--   $X,Y\in\{0,1\}$, $Z\in\{0,1,\perp\}$ (`Option (Fin 2)`, `none` $=\perp$). The **Table I source** has slices $M_z(x,y)=P(X=x,Y=y,Z=z)$ (D.1):
--   $$M_0=\tfrac1{36}\begin{pmatrix}5&2\\2&0\end{pmatrix},\quad M_1=\tfrac1{36}\begin{pmatrix}0&2\\2&5\end{pmatrix},\quad M_\perp=\tfrac1{36}\begin{pmatrix}5&4\\4&5\end{pmatrix}$$
--   (row $x$, column $y$; Table I prints rows $y$, columns $x$, and all slices are symmetric). Its marginal is $P_{XY}=\frac1{18}\begin{pmatrix}5&4\\4&5\end{pmatrix}$ (D.3).
--
--   - The latent channel (5)/(D.5): $P(L=1\mid x,y)=\begin{pmatrix}0&1/2\\1/2&1\end{pmatrix}_{x,y}$. Eve's channel is (D.5) followed by $\mathrm{BEC}_{1/2}$; the decoupler $J$ is (D.5) followed by $\mathrm{BSC}_{1/5}$.
--   - $A=\frac1{18}\begin{pmatrix}4&2\\2&1\end{pmatrix}$, $B=\frac1{18}\begin{pmatrix}1&2\\2&4\end{pmatrix}$ (6), and the source $(X,Y,J)$ with slices $A$ ($J=0$) and $B$ ($J=1$).
--   - **Appendix G**: for $t$, $d=t^2+(1-t)^2$, $\delta=t^2/d$ (G.1); $C_0=\begin{pmatrix}d/2&t(1-t)/2\\t(1-t)/2&0\end{pmatrix}$, $C_1=\begin{pmatrix}0&t(1-t)/2\\t(1-t)/2&d/2\end{pmatrix}$ (G.3); the source $(X,Y,Z=\mathrm{BEC}_\epsilon(L))$, $P(x,y,z)=\sum_lC_l(x,y)\,\mathrm{BEC}_\epsilon(l,z)$.
--
--   **Formalization Note** The sources are functions on the product alphabet; that they are laws (for the parameter ranges of the paper) is checked by hand and used only in proofs.
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Table I and Eqs. (5)-(6), p. 3; Eqs. (D.1)-(D.7), pp. 10-11; Eqs. (G.1)-(G.3), p. 13

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory

set_option autoImplicit false

open Classical

noncomputable section

/-!
The bound-information source of Table I and its auxiliary objects (Pauwels, Gisin, Renner,
arXiv:2607.25838v2, Table I and Eqs. (5)-(6), p. 3; Eqs. (D.1)-(D.7), pp. 10-11), and the
two-parameter family of Appendix G (Eqs. (G.1)-(G.3), p. 13).

`X, Y ∈ {0,1}` are `Fin 2`; Eve's `Z ∈ {0, 1, ⊥}` is `Option (Fin 2)`, with `none = ⊥` and
`some l = l`. A slice `M_z` is the matrix `M_z(x, y) = P(X = x, Y = y, Z = z)` with row `x` and
column `y` (all slices here are symmetric). Table I prints rows `y` and columns `x`; its entries
are those of (D.1).
-/

namespace BoundInfo

/-- The slices (D.1) of the Table I source:
`M₀ = (1/36)[[5,2],[2,0]]`, `M₁ = (1/36)[[0,2],[2,5]]`, `M_⊥ = (1/36)[[5,4],[4,5]]`. -/
def tableISlice : Option (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ
  | none => (1 / 36 : ℝ) • !![5, 4; 4, 5]
  | some l => if l = 0 then (1 / 36 : ℝ) • !![5, 2; 2, 0] else (1 / 36 : ℝ) • !![0, 2; 2, 5]

/-- The Table I source `P(x, y, z) = M_z(x, y)`. -/
def tableI : Fin 2 × Fin 2 × Option (Fin 2) → ℝ :=
  fun p => tableISlice p.2.2 p.1 p.2.1

/-- The honest marginal (D.3), `P_{XY} = (1/18)[[5,4],[4,5]]`. -/
def tableIMarginal : Fin 2 × Fin 2 → ℝ :=
  fun p => ((1 / 18 : ℝ) • !![5, 4; 4, 5] : Matrix (Fin 2) (Fin 2) ℝ) p.1 p.2

/-- The latent-bit channel (5)/(D.5), `P(L = 1 | x, y) = [[0, 1/2], [1/2, 1]]_{x,y}`. -/
def latentChannel : Fin 2 × Fin 2 → Fin 2 → ℝ :=
  fun p l =>
    let q : ℝ := (!![0, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ) p.1 p.2
    if l = 1 then q else 1 - q

/-- The `J`-slice `A = P_{XY,J=0} = (1/18)[[4,2],[2,1]]` of (6)/(D.6). -/
def matA : Matrix (Fin 2) (Fin 2) ℝ := (1 / 18 : ℝ) • !![4, 2; 2, 1]

/-- The `J`-slice `B = P_{XY,J=1} = (1/18)[[1,2],[2,4]]` of (6)/(D.7). -/
def matB : Matrix (Fin 2) (Fin 2) ℝ := (1 / 18 : ℝ) • !![1, 2; 2, 4]

/-- The source `(X, Y, J)` with slices `A` (for `J = 0`) and `B` (for `J = 1`). -/
def sourceJ : Fin 2 × Fin 2 × Fin 2 → ℝ :=
  fun p => if p.2.2 = 0 then matA p.1 p.2.1 else matB p.1 p.2.1

/-- Eve's channel `P_{Z|XY}`: the latent channel (D.5) followed by `BEC_{1/2}`. -/
def eveChannelZ : Fin 2 × Fin 2 → Option (Fin 2) → ℝ :=
  compose latentChannel (bec (1 / 2))

/-- The decoupling channel `P_{J|XY}`: the latent channel (D.5) followed by `BSC_{1/5}`. -/
def eveChannelJ : Fin 2 × Fin 2 → Fin 2 → ℝ :=
  compose latentChannel (bsc (1 / 5))

/-! ### The two-parameter family of Appendix G -/

/-- `d = t² + (1 − t)²` (G.1). -/
def gD (t : ℝ) : ℝ := t ^ 2 + (1 - t) ^ 2

/-- `δ = t² / d` (G.1). -/
def gDelta (t : ℝ) : ℝ := t ^ 2 / gD t

/-- The latent-bit slices (G.3): `C₀ = [[d/2, t(1−t)/2], [t(1−t)/2, 0]]`,
`C₁ = [[0, t(1−t)/2], [t(1−t)/2, d/2]]`. -/
def gLatentSlice (t : ℝ) (l : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if l = 0 then !![gD t / 2, t * (1 - t) / 2; t * (1 - t) / 2, 0]
  else !![0, t * (1 - t) / 2; t * (1 - t) / 2, gD t / 2]

/-- The Appendix G source `(X, Y, Z = BEC_ϵ(L))`, `P(x, y, z) = ∑ₗ C_l(x, y) BEC_ϵ(l, z)`. -/
def gSource (t ε : ℝ) : Fin 2 × Fin 2 × Option (Fin 2) → ℝ :=
  fun p => ∑ l : Fin 2, gLatentSlice t l p.1 p.2.1 * bec ε l p.2.2

end BoundInfo


