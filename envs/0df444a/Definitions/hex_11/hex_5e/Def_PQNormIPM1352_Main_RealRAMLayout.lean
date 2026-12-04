-- Prove2me | Definitions.hex_11.hex_5e.Def_PQNormIPM1352_Main_RealRAMLayout
-- name    : PQNormIPM1352_Main_RealRAMLayout
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-04T16:11:10.234683+00:00
-- url     : https://prove2.me/theorems/115ecdc7-b6c9-5ef9-9fc6-e857efd32eb8
-- title:
--   Memory layout for the subroutines of Algorithm 1 on the real RAM (pattern, values, point, output pointer)
-- statement:
--   Memory layout for the subroutines of Algorithm 1 on the real RAM with explicit memory (definition `PQNormIPM1352_Main_RealRAM`), used to state the running-time claims of Lemma 7 and Lemma 11 on that machine.
--
--   **Input layout.** Fix an address $\mathrm{base}\ge4$. For a sparsity pattern with $s$ entries in an $m\times n$ matrix, entry values $a\in\mathbb R^s$, a point $x\in\mathbb R^{m+n+s}$ and scalars $p,q,\delta,\eta$:
--
--   $$
--   N[0]=m,\quad N[1]=n,\quad N[2]=s,\qquad R[0]=p,\quad R[1]=q,\quad R[2]=\delta,\quad R[3]=\eta ,
--   $$
--
--   and for $k<s$ the row and the column of entry $k$ are in the index cells $N[\mathrm{base}+2k]$ and $N[\mathrm{base}+2k+1]$, its value $a_k$ is in the real cell $R[\mathrm{base}+k]$, and the coordinates of $x$ are in $R[\mathrm{base}+s+i]$ for $i<m+n+s$. All other cells are $0$, no solver operator is built, and the accumulated cost is $0$.
--
--   **Output convention.** The index cell $N[3]$ is the output pointer: the output vector of length $D$ of a configuration is $(R[N[3]+i])_{i<D}$.
--
--   **Formalization Note.** The layout of the pattern is the one of the main statement (`initConfig` of `PQNormIPM1352_Main_RealRAM`). The paper fixes no machine model and no memory layout; any layout computable from this one in $O(s)$ steps gives the same asymptotic statements.
-- source:
--   Marco Pirazzini, Daniel Spielman, A Fast and Accurate Algorithm for the p → q Norm of Sparse Non-Negative Matrices, STOC 2027 submission #1352 (October 2026), Lemma 7 (p. 9) and Lemma 11 (p. 17); the paper fixes no machine model

import Mathlib
import Definitions.hex_f0.hex_00.Def_PQNormIPM1352_Main_Sparse
import Definitions.hex_f8.hex_ce.Def_PQNormIPM1352_Main_Barrier
import Definitions.hex_2a.hex_de.Def_PQNormIPM1352_Main_RealRAM

/-!
# Memory layout for the subroutines of Algorithm 1 on the real RAM

Pirazzini–Spielman, STOC 2027 submission #1352, Lemma 7 (p. 9) and Lemma 11 (p. 17). The machine
is the real RAM with explicit memory of `Def_PQNormIPM1352_Main_RealRAM`. This file fixes how a
sparsity pattern, the entry values, a point of `ℝ^{m+n+s}` and the scalar parameters are placed in
memory, and where a subroutine reports the address of its output vector.
-/

namespace PQNormIPM1352.Main

/-- The initial configuration of a subroutine on the pattern `P` with entry values `a`, a point
`x ∈ ℝ^{m+n+s}` and scalars `p, q, δ, η`, the arrays being placed at address `base`:
`N[0] = m`, `N[1] = n`, `N[2] = s`; `R[0] = p`, `R[1] = q`, `R[2] = δ`, `R[3] = η`; for `k < s`
the row and the column of entry `k` are in `N[base + 2k]` and `N[base + 2k + 1]` and its value
`a k` is in `R[base + k]`; the coordinates of `x` are in `R[base + s + i]`, `i < m + n + s`.
All other cells are `0`, no operator is built and the cost is `0`. The index cell `N[3]` is the
*output pointer*: a subroutine reports the address of its output vector there. Statements using
this layout assume `base ≥ 4`. -/
noncomputable def subConfig (base : ℕ) {m n s : ℕ} (P : SparsePattern m n s) (a : Fin s → ℝ)
    (x : Vec (m + n + s)) (p q δ η : ℝ) : Config where
  pc := 0
  R := fun c =>
    if c = 0 then p else if c = 1 then q else if c = 2 then δ else if c = 3 then η
    else if base ≤ c ∧ c - base < s then finArr a (c - base)
    else if base + s ≤ c ∧ c - (base + s) < m + n + s then finArr (fun i => x i) (c - (base + s))
    else 0
  N := fun c =>
    if c = 0 then m else if c = 1 then n else if c = 2 then s
    else if base ≤ c ∧ (c - base) / 2 < s then
      (if (c - base) % 2 = 0 then P.rowFn ((c - base) / 2) else P.colFn ((c - base) / 2))
    else 0
  store := []
  cost := 0

/-- The output vector of length `D` of a configuration: the real cells from the address held in
the output pointer `N[3]`. -/
noncomputable def outVec (c : Config) (D : ℕ) : Vec D := arrVec D fun i => c.R (c.N 3 + i)

end PQNormIPM1352.Main


