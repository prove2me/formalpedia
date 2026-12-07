-- Prove2me | Definitions.hex_a6.hex_f3.Def_NeutronDiffQ_ChangeBasis
-- name    : NeutronDiffQ_ChangeBasis
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:50.501185+00:00
-- url     : https://prove2.me/theorems/a6f37fcf-1dc9-52a7-b24f-929a543517b2
-- title:
--   Cell-local change of basis $R_{L,1D}$, $T_h$, $\tilde T_h$ and $S_a,S_f$ (Appendix D)
-- statement:
--   Let $h=1/n$. **Cell values** (D5)-(D6). $S_a$ and $S_f$ are the diagonal $M\times M$ matrices ($M=n^3$) of the values of $\Sigma_a$ and $\nu\Sigma_f$ on the mesh cells $c_{pqr}$.
--
--   **1D change of basis** (D8)-(D17). On each cell $e_p=[(p-1)h,ph]$ let $\Psi_{p,0}=h^{-1/2}\mathbf 1_{e_p}$ and $\Psi_{p,1}=\sqrt{3/h}\,(2(x-(p-1)h)/h-1)\mathbf 1_{e_p}$ (an orthonormal family). The matrix $R_{L,1D}\in\mathbb R^{(2/h)\times(1/h-1)}$, rows $(p,s)$ in the order $\Psi_{1,0},\Psi_{1,1},\Psi_{2,0},\dots$, expresses the hat functions in this basis: column $i$ has entries
--   $$\tfrac{\sqrt h}{2},\ \tfrac{\sqrt h}{2\sqrt3}\ \text{ on cell }e_i,\qquad \tfrac{\sqrt h}{2},\ -\tfrac{\sqrt h}{2\sqrt3}\ \text{ on cell }e_{i+1},$$
--   and zeros elsewhere (the matrix printed on p. 45).
--
--   **3D** (D27), (D30). $T_h=\pi_l^T(R_{L,1D}\otimes R_{L,1D}\otimes R_{L,1D})$, where $\pi_l$ reorders the tensor ordering $|p\rangle|s_1\rangle|q\rangle|s_2\rangle|r\rangle|s_3\rangle$ into the cell-first ordering $|p\rangle|q\rangle|r\rangle|s_1\rangle|s_2\rangle|s_3\rangle$, and $\tilde T_h=h^{-3/2}T_h$.
--
--   These matrices factor the absorption and fission matrices (Lemma 25).
--
--   **Formalization Note** $R_{L,1D}$ is defined by its printed entries (the identity (D17) holds a.e., the cells being closed). The rows of $T_h$ are indexed by the cell-first pair $((p,q,r),(s_1,s_2,s_3))$, which is exactly what $\pi_l^T$ produces; the cell index set is a finite type, so no explicit enumeration of cells is needed.
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Appendix D, (D5)-(D9), (D17), (D19), (D27), (D30), pp. 44-46

import Mathlib
import Definitions.hex_6b.hex_42.Def_NeutronDiffQ_FEM

open scoped Matrix

/-!
The change of basis of Appendix D of arXiv:2604.05098v2 (pp. 44-47), `h = 1/n`:

* the diagonal cell-value matrices `S_a`, `S_f` (D5)-(D6);
* the `(2/h) × (1/h − 1)` matrix `R_{L,1D}` (D17) expressing the hat functions in the
  cell-local orthonormal basis `Ψ_{p,0} = h^{-1/2} 1_{e_p}`,
  `Ψ_{p,1} = √(3/h)(2(x − (p−1)h)/h − 1) 1_{e_p}` (D8)-(D9);
* `T_h = π_lᵀ (R_{L,1D} ⊗ R_{L,1D} ⊗ R_{L,1D})` (D27) and `T̃_h = h^{-3/2} T_h` (D30).

Cells are indexed by `p : Fin 3 → Fin n` (the paper's `c_pqr`, 1-based `p + 1`), local basis
indices by `s : Fin 3 → Fin 2`; the row index of `T_h` is the cell-first pair `(p, s)`, which is
what the permutation `π_lᵀ` produces from the tensor ordering `(p₁, s₁, p₂, s₂, p₃, s₃)`.
-/

namespace NeutronDiffQ

/-- **(D5)/(D6)**: the diagonal `M × M` matrix of the cell values of a coefficient
(`S_a` for `Σa`, `S_f` for `νΣf`). -/
noncomputable def cellDiag (f : E3 → ℝ) (n : ℕ) : Matrix (Fin 3 → Fin n) (Fin 3 → Fin n) ℝ :=
  Matrix.diagonal fun p => cellValue f n p

/-- **`R_{L,1D}`** (p. 45), `h = 1/n`: rows `(p, s)` (cell `e_{p+1}`, local function `Ψ_{p+1,s}`),
columns the interior nodes `i` (the paper's node `i + 1`). Column `i` has `√h/2, √h/(2√3)` in the
rows of the cell left of the node and `√h/2, −√h/(2√3)` in the rows of the cell right of it. -/
noncomputable def R1D (n : ℕ) : Matrix (Fin n × Fin 2) (Fin (n - 1)) ℝ :=
  fun ps i =>
    let h : ℝ := 1 / n
    if (ps.1 : ℕ) = i then
      (if ps.2 = 0 then Real.sqrt h / 2 else Real.sqrt h / (2 * Real.sqrt 3))
    else if (ps.1 : ℕ) = (i : ℕ) + 1 then
      (if ps.2 = 0 then Real.sqrt h / 2 else -(Real.sqrt h / (2 * Real.sqrt 3)))
    else 0

/-- **(D27)**: `T_h = π_lᵀ (R_{L,1D} ⊗ R_{L,1D} ⊗ R_{L,1D})`, rows in cell-first order `(p, s)`. -/
noncomputable def Th (n : ℕ) : Matrix ((Fin 3 → Fin n) × (Fin 3 → Fin 2)) (Node 3 n) ℝ :=
  fun ps m => ∏ i, R1D n (ps.1 i, ps.2 i) (m i)

/-- **(D30)**: `T̃_h = h^{-3/2} T_h`. -/
noncomputable def Ttilde (n : ℕ) : Matrix ((Fin 3 → Fin n) × (Fin 3 → Fin 2)) (Node 3 n) ℝ :=
  ((1 / (n : ℝ)) ^ (-(3 / 2 : ℝ))) • Th n

end NeutronDiffQ


