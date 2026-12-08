-- Prove2me | Definitions.hex_a5.hex_86.Def_SFHeisGap_Hamiltonian
-- name    : SFHeisGap_Hamiltonian
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:42.029163+00:00
-- url     : https://prove2.me/theorems/a5864a3d-01d0-557b-a3c9-b3bee8816e86
-- title:
--   Heisenberg Hamiltonian with fields (Eqs. (1)-(2)) and the Suzuki-Fisher class $\mathsf{SF}(n)$ (Definition 1)
-- statement:
--   On a simple graph $G=(V,E)$, $V=\{0,\dots,n-1\}$, one qubit per vertex, with real couplings $J^z,J^{xx},J^{yy},J^{xy},J^{yx}$ per edge and real fields $\mu^x,\mu^y,\mu^z$ per vertex, the Hamiltonian (1)-(2) is
--   $$H=-\sum_{(i,j)\in E}\big(J^z_{ij}Z_iZ_j+J^{xx}_{ij}X_iX_j+J^{yy}_{ij}Y_iY_j+J^{xy}_{ij}X_iY_j+J^{yx}_{ij}Y_iX_j\big)-\sum_{i\in V}(\mu^x_iX_i+\mu^y_iY_i+\mu^z_iZ_i),$$
--   each edge listed once as $(i,j)$ with $i<j$. The data are Suzuki-Fisher (Definition 1) if $\big\|\begin{pmatrix}J^{xx}_{ij}&J^{xy}_{ij}\\J^{yx}_{ij}&J^{yy}_{ij}\end{pmatrix}\big\|\le J^z_{ij}$ on every edge (Eq. (3)) and $\mu^z_i\ge0$ on every vertex; the transverse fields $\mu^x,\mu^y$ are arbitrary. An operator $H$ is in $\mathsf{SF}(n)$ if it is the Hamiltonian of some Suzuki-Fisher data. $\sum_iZ_i$ is the total Z-field operator.
--
--   Formalization note: the norm in Eq. (3) is not named in the paper; it is read as the operator (spectral) norm, the largest singular value. For $J^{xy}=J^{yx}=0$ this gives the paper's $J^z\ge\max\{|J^{xx}|,|J^{yy}|\}$.
-- source:
--   Bravyi, Gosset, Liu and Wong, Efficient quantum algorithm for Heisenberg spin systems, arXiv:2607.14401v1, Eqs. (1)-(3) and Definition 1, p. 2

import Mathlib
import Definitions.hex_4f.hex_10.Def_SFHeisGap_Basic

/-!
The anisotropic Heisenberg Hamiltonian with external fields, Eqs. (1)-(2), and the Suzuki-Fisher
class `SF(n)`, Definition 1 (arXiv:2607.14401v1, p. 2).
-/

namespace SFHeisGap

open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The data of a Hamiltonian of the form (1)-(2) on `n` qubits: a simple graph `G` on the
vertex set `Fin n` (one qubit per vertex) and real coefficients. Each edge `{i, j}` is listed
once, with the orientation `i < j`; its couplings are `Jz i j`, `Jxx i j`, `Jyy i j`, `Jxy i j`,
`Jyx i j` (values at other pairs are never used). `μx i`, `μy i`, `μz i` are the magnetic fields
at vertex `i`. -/
structure HeisData (n : ℕ) where
  /-- the interaction graph `G = (V, E)`, `V = Fin n` -/
  G : SimpleGraph (Fin n)
  /-- `J^z_{i,j}` -/
  Jz : Fin n → Fin n → ℝ
  /-- `J^{xx}_{i,j}` -/
  Jxx : Fin n → Fin n → ℝ
  /-- `J^{yy}_{i,j}` -/
  Jyy : Fin n → Fin n → ℝ
  /-- `J^{xy}_{i,j}` (coefficient of `X_i Y_j`) -/
  Jxy : Fin n → Fin n → ℝ
  /-- `J^{yx}_{i,j}` (coefficient of `Y_i X_j`) -/
  Jyx : Fin n → Fin n → ℝ
  /-- `µ^x_i` -/
  μx : Fin n → ℝ
  /-- `µ^y_i` -/
  μy : Fin n → ℝ
  /-- `µ^z_i` -/
  μz : Fin n → ℝ

namespace HeisData

variable {n : ℕ}

open Classical in
/-- The edges of `G`, each listed once as an ordered pair `(i, j)` with `i < j`. -/
def edges (D : HeisData n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ D.G.Adj p.1 p.2

/-- The two-qubit term (2): `H_{i,j} = J^z Z_iZ_j + J^{xx} X_iX_j + J^{yy} Y_iY_j + J^{xy} X_iY_j
+ J^{yx} Y_iX_j`. -/
def bondTerm (D : HeisData n) (i j : Fin n) : QOp n :=
  (D.Jz i j : ℂ) • (onQubit i pauliZ * onQubit j pauliZ)
    + (D.Jxx i j : ℂ) • (onQubit i pauliX * onQubit j pauliX)
    + (D.Jyy i j : ℂ) • (onQubit i pauliY * onQubit j pauliY)
    + (D.Jxy i j : ℂ) • (onQubit i pauliX * onQubit j pauliY)
    + (D.Jyx i j : ℂ) • (onQubit i pauliY * onQubit j pauliX)

/-- The Hamiltonian (1): `H = −∑_{(i,j) ∈ E} H_{i,j} − ∑_{i ∈ V} (µ^x_i X_i + µ^y_i Y_i + µ^z_i Z_i)`. -/
def ham (D : HeisData n) : QOp n :=
  -(∑ p ∈ D.edges, D.bondTerm p.1 p.2)
    - ∑ i : Fin n, ((D.μx i : ℂ) • onQubit i pauliX + (D.μy i : ℂ) • onQubit i pauliY
        + (D.μz i : ℂ) • onQubit i pauliZ)

/-- The `2 × 2` real coupling matrix `[[J^{xx}, J^{xy}], [J^{yx}, J^{yy}]]` of an edge (Eq. (3)). -/
def couplingMat (D : HeisData n) (i j : Fin n) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![D.Jxx i j, D.Jxy i j; D.Jyx i j, D.Jyy i j]

/-- Definition 1: the data define a Suzuki-Fisher Hamiltonian. On every edge the `ZZ` coupling is
ferromagnetic and dominant, `‖[[J^{xx}, J^{xy}], [J^{yx}, J^{yy}]]‖ ≤ J^z` (Eq. (3)), where `‖·‖`
is the operator (spectral) norm, i.e. the largest singular value; and every Z-field is
non-negative, `µ^z_i ≥ 0`. The transverse fields `µ^x`, `µ^y` are unrestricted. -/
def IsSF (D : HeisData n) : Prop :=
  (∀ p ∈ D.edges, ‖D.couplingMat p.1 p.2‖ ≤ D.Jz p.1 p.2) ∧ ∀ i, 0 ≤ D.μz i

end HeisData

/-- `H ∈ SF(n)`: the `n`-qubit operator `H` is a Suzuki-Fisher Hamiltonian, i.e. it equals the
Hamiltonian (1)-(2) of some data satisfying Definition 1. -/
def IsSFHam {n : ℕ} (H : QOp n) : Prop :=
  ∃ D : HeisData n, D.IsSF ∧ D.ham = H

/-- The total Z-field operator `∑_{i ∈ V} Z_i`. -/
def sumZ (n : ℕ) : QOp n := ∑ i : Fin n, onQubit i pauliZ

end

end SFHeisGap


