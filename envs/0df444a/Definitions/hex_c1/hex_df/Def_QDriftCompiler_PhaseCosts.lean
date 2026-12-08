-- Prove2me | Definitions.hex_c1.hex_df.Def_QDriftCompiler_PhaseCosts
-- name    : QDriftCompiler_PhaseCosts
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:55.942083+00:00
-- url     : https://prove2.me/theorems/c1df3d70-6c79-5c6f-b925-9cc32e3ef9b7
-- title:
--   Gate-count cost sums of the phase-estimation analysis and the error-budget split
-- statement:
--   Rounds $j=1,\dots,m$ are indexed by `j : Fin m`, round $j$ being `j.val + 1`.
--
--   - `qdriftPhaseCost m ε` $=\sum_{j=1}^m\frac{4^j\pi^2}{\varepsilon_j}$, the qDRIFT gate count $\sum_jN(j)$ of Eq. (E5).
--   - `trotterPhaseCost m L ΛA ε` $=\sum_{j=1}^m8L^2\Big(\frac{2\pi^3\Lambda_A^38^j}{\varepsilon_j}\Big)^{1/2}$, the second-order random Trotter count of Eq. (E17).
--   - `optimalSplit m εtot` $=\big(\varepsilon_{tot}\frac{2^j}{2(2^m-1)}\big)_{j=1}^m$, the split of Eqs. (E6) and (E18).
--
--   **Formalization Note.** Only the cost sums are defined; the phase-estimation protocol of Cleve et al. is not formalized.
-- source:
--   arXiv:1811.08017v2, Eq. (E5) (p. 9), Eq. (E17) (p. 10), Eqs. (E6), (E18)

import Mathlib

noncomputable section

namespace QDriftCompiler

/-!
# Gate-count cost functions of the phase-estimation analysis

E. Campbell, *A random compiler for fast Hamiltonian simulation*, arXiv:1811.08017v2,
Appendix E: Eq. (E5) (p. 9) and Eq. (E17) (p. 10). The rounds `j = 1, …, m` are indexed by
`j : Fin m`, round `j` being the paper's `j.val + 1`. Only the cost sums and the split of the
error budget are defined; the phase-estimation protocol itself is not formalized.
-/

/-- The qDRIFT cost `Σ_{j=1}^m N(j)` with `N(j) = 4^j π² / ε_j` (Eq. (E5), p. 9). -/
def qdriftPhaseCost (m : ℕ) (ε : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (4 : ℝ) ^ (j.val + 1) * Real.pi ^ 2 / ε j

/-- The second-order random Trotter cost `Σ_{j=1}^m N(j)` with
`N(j) = 8 L² (2 π³ Λ_A³ 8^j / ε_j)^{1/2}` (Eq. (E17), p. 10). -/
def trotterPhaseCost (m L : ℕ) (ΛA : ℝ) (ε : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m,
    8 * (L : ℝ) ^ 2 * Real.sqrt (2 * Real.pi ^ 3 * ΛA ^ 3 * (8 : ℝ) ^ (j.val + 1) / ε j)

/-- The split of the error budget of Eqs. (E6) and (E18):
`ε_j = ε_tot · 2^j / (2(2^m − 1))`. -/
def optimalSplit (m : ℕ) (εtot : ℝ) : Fin m → ℝ :=
  fun j => εtot * (2 : ℝ) ^ (j.val + 1) / (2 * ((2 : ℝ) ^ m - 1))

end QDriftCompiler


