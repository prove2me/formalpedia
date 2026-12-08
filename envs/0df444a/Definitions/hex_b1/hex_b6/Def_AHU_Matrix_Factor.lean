-- Prove2me | Definitions.hex_b1.hex_b6.Def_AHU_Matrix_Factor
-- name    : AHU_Matrix_Factor
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:37.136079+00:00
-- url     : https://prove2.me/theorems/b1b64457-3e85-5c71-9c36-879ef6332e0c
-- title:
--   Algorithm 6.1 / the procedure FACTOR(A, m, p) of Fig. 6.4 (pp. 235–236), as a relation on runs
-- statement:
--   `Factor A L U P` says that some execution of the recursive procedure $\mathrm{FACTOR}(A,m,p)$ of Fig. 6.4 on the $m\times p$ matrix $A$ over a field returns $(L,U,P)$. Algorithm 6.1 on a nonsingular $n\times n$ matrix $M$ ($n$ a power of $2$) calls $\mathrm{FACTOR}(M,n,n)$.
--
--   - Lines 1–4 ($m=1$): $L=[1]$; find a column $c$ of $A$ having a nonzero element, let $P$ be the $p\times p$ permutation matrix which interchanges columns $1$ and $c$, and $U=AP$.
--   - Lines 5–17 ($m>1$): partition $A$ into $(m/2)\times p$ matrices $B$ (top) and $C$ (bottom); $\mathrm{FACTOR}(B,m/2,p)=(L_1,U_1,P_1)$; $D=CP_1^{-1}$; $E,F$ the first $m/2$ columns of $U_1$ and $D$; $G=D-FE^{-1}U_1$; $G'$ the rightmost $p-m/2$ columns of $G$; $\mathrm{FACTOR}(G',m/2,p-m/2)=(L_2,U_2,P_2)$; $P_3$ the $p\times p$ permutation matrix with $I_{m/2}$ upper left and $P_2$ lower right; $H=U_1P_3^{-1}$; $L=\begin{bmatrix}L_1&O\\FE^{-1}&L_2\end{bmatrix}$; $U$ the $m\times p$ matrix with $H$ in the upper half and $O_{m/2}$, $U_2$ in the lower half; $P=P_3P_1$.
--
--   **Formalization Note** The procedure is formalized relationally (an inductive predicate on runs) because line 2 leaves the choice of the column $c$ open. A branch in which no column with a nonzero element exists (line 2), or in which $E^{-1}$ does not exist (line 9), has no run: the procedure cannot continue. The recursive case is taken when $m=h+h$ with $h=m/2$; since Algorithm 6.1 starts with $m=n$ a power of $2$, every call has $m$ a power of $2$, as on p. 237. Rows and columns are numbered from $0$, so the book's column $1$ is index $0$. Halves and first/last columns are the `Fin.castAdd`/`Fin.natAdd` blocks; block matrices are assembled with `finSumFinEquiv`. Inverses $P_1^{-1}$, $E^{-1}$, $P_3^{-1}$ are Mathlib's matrix inverse; $E$ is required to be nonsingular in the step, and $P_1$, $P_3$ are permutation matrices in every run.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Algorithm 6.1 and Fig. 6.4, pp. 235–236

import Mathlib

/-!
Algorithm 6.1 (LUP decomposition) and the recursive procedure FACTOR of Fig. 6.4 — Aho, Hopcroft &
Ullman, *The Design and Analysis of Computer Algorithms* (1974), §6.4, pp. 235–236.

Entries lie in a field `K` (standing assumption of §§6.3–6.5, p. 232). An `m × p` matrix is a
`Matrix (Fin m) (Fin p) K`; rows and columns are numbered from `0` (the book's row/column `1` is
index `0`).

FACTOR is formalized *relationally*: `Factor A L U P` says that some execution of
`FACTOR(A, m, p)` returns `(L, U, P)`. Line 2 ("find, if possible, a column `c` of `A` having a
nonzero element") leaves the choice of `c` open, so a matrix may have several runs; when no such
column exists, or when `E⁻¹` does not exist at line 9, the procedure cannot continue and that
branch has no run. The recursive case is taken for `m = m/2 + m/2` (`m > 1` even); the input of
Algorithm 6.1 has `m = n` a power of `2`, so every call has `m` a power of `2` (p. 237).

Block conventions: a matrix with `h + h` rows has upper half the rows `Fin.castAdd h i` and lower
half the rows `Fin.natAdd h i`; a matrix with `h + q` columns has first `h` columns
`Fin.castAdd q j` and last `q` columns `Fin.natAdd h j`. These agree with
`finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b)`, used to assemble block matrices.
-/

namespace AHU.Matrix

variable {K : Type*} [Field K]

/-- Upper half `B` of a matrix with `h + h` rows (line 5, Fig. 6.2(a)). -/
def topRows {h p : ℕ} (A : _root_.Matrix (Fin (h + h)) (Fin p) K) :
    _root_.Matrix (Fin h) (Fin p) K :=
  A.submatrix (Fin.castAdd h) id

/-- Lower half `C` of a matrix with `h + h` rows (line 5, Fig. 6.2(a)). -/
def bottomRows {h p : ℕ} (A : _root_.Matrix (Fin (h + h)) (Fin p) K) :
    _root_.Matrix (Fin h) (Fin p) K :=
  A.submatrix (Fin.natAdd h) id

/-- The first `h` columns of a matrix with `h + q` columns (line 8). -/
def firstCols {r h q : ℕ} (X : _root_.Matrix (Fin r) (Fin (h + q)) K) :
    _root_.Matrix (Fin r) (Fin h) K :=
  X.submatrix id (Fin.castAdd q)

/-- The rightmost `q` columns of a matrix with `h + q` columns (line 10). -/
def lastCols {r h q : ℕ} (X : _root_.Matrix (Fin r) (Fin (h + q)) K) :
    _root_.Matrix (Fin r) (Fin q) K :=
  X.submatrix id (Fin.natAdd h)

/-- The `p × p` permutation matrix interchanging columns `1` and `c` (line 2): right
multiplication by it interchanges columns `0` and `c` (0-based) of a `1 × p` matrix. -/
def swapCols {p : ℕ} (c : Fin p) : _root_.Matrix (Fin p) (Fin p) K :=
  (Equiv.swap (⟨0, c.pos⟩ : Fin p) c).permMatrix K

/-- `P₃`: the `p × p` permutation matrix with `I_{m/2}` in the upper left and `P₂` in the lower
right, zeros elsewhere (line 12, Fig. 6.3(a)); here `p = h + q`, `h = m/2`. -/
def embedPerm {h q : ℕ} (P2 : _root_.Matrix (Fin q) (Fin q) K) :
    _root_.Matrix (Fin (h + q)) (Fin (h + q)) K :=
  _root_.Matrix.reindex finSumFinEquiv finSumFinEquiv (_root_.Matrix.fromBlocks 1 0 0 P2)

/-- `L` of line 14 (Fig. 6.3(c)): the `m × m` matrix with `L₁` upper left, `O_{m/2}` upper right,
`F E⁻¹` lower left and `L₂` lower right. -/
def assembleL {h : ℕ} (L1 : _root_.Matrix (Fin h) (Fin h) K) (FEinv : _root_.Matrix (Fin h) (Fin h) K)
    (L2 : _root_.Matrix (Fin h) (Fin h) K) : _root_.Matrix (Fin (h + h)) (Fin (h + h)) K :=
  _root_.Matrix.reindex finSumFinEquiv finSumFinEquiv (_root_.Matrix.fromBlocks L1 0 FEinv L2)

/-- `U` of line 15 (Fig. 6.3(c)): the `m × p` matrix with `H` in the upper half and `O_{m/2}`
followed by `U₂` in the lower half. -/
def assembleU {h q : ℕ} (H : _root_.Matrix (Fin h) (Fin (h + q)) K)
    (U2 : _root_.Matrix (Fin h) (Fin q) K) : _root_.Matrix (Fin (h + h)) (Fin (h + q)) K :=
  _root_.Matrix.reindex finSumFinEquiv (Equiv.refl _)
    (_root_.Matrix.fromRows H
      (_root_.Matrix.reindex (Equiv.refl _) finSumFinEquiv
        (_root_.Matrix.fromCols (0 : _root_.Matrix (Fin h) (Fin h) K) U2)))

/-- `Factor A L U P`: some execution of `FACTOR(A, m, p)` (Fig. 6.4) on the `m × p` matrix `A`
returns `(L, U, P)`.

* `base` — lines 1–4 (`m = 1`): `L = [1]`; `c` is a column of `A` with a nonzero element;
  `P` interchanges columns `1` and `c`; `U = AP`.
* `step` — lines 5–17 (`m = h + h`, `h = m/2`, `p = h + q`, `q = p − m/2`):
  `B, C` the halves of `A` (5); `FACTOR(B, m/2, p) = (L₁, U₁, P₁)` (6); `D = C P₁⁻¹` (7);
  `E, F` the first `m/2` columns of `U₁, D` (8); `E⁻¹` must exist (9), `G = D − F E⁻¹ U₁` (9);
  `G'` the rightmost `p − m/2` columns of `G` (10); `FACTOR(G', m/2, p − m/2) = (L₂, U₂, P₂)` (11);
  `P₃` (12); `H = U₁ P₃⁻¹` (13); `L`, `U` as in Fig. 6.3(c) (14, 15); `P = P₃ P₁` (16). -/
inductive Factor : {m p : ℕ} → _root_.Matrix (Fin m) (Fin p) K → _root_.Matrix (Fin m) (Fin m) K →
    _root_.Matrix (Fin m) (Fin p) K → _root_.Matrix (Fin p) (Fin p) K → Prop
  | base {p : ℕ} (A : _root_.Matrix (Fin 1) (Fin p) K) (c : Fin p) (hc : A 0 c ≠ 0) :
      Factor A 1 (A * swapCols c) (swapCols c)
  | step {h q : ℕ} (A : _root_.Matrix (Fin (h + h)) (Fin (h + q)) K)
      (L1 : _root_.Matrix (Fin h) (Fin h) K) (U1 : _root_.Matrix (Fin h) (Fin (h + q)) K)
      (P1 : _root_.Matrix (Fin (h + q)) (Fin (h + q)) K)
      (L2 : _root_.Matrix (Fin h) (Fin h) K) (U2 : _root_.Matrix (Fin h) (Fin q) K)
      (P2 : _root_.Matrix (Fin q) (Fin q) K)
      (h6 : Factor (topRows A) L1 U1 P1)
      (h9 : IsUnit (firstCols U1).det)
      (h11 : Factor
        (lastCols (bottomRows A * P1⁻¹ - firstCols (bottomRows A * P1⁻¹) * (firstCols U1)⁻¹ * U1))
        L2 U2 P2) :
      Factor A
        (assembleL L1 (firstCols (bottomRows A * P1⁻¹) * (firstCols U1)⁻¹) L2)
        (assembleU (U1 * (embedPerm (h := h) P2)⁻¹) U2)
        (embedPerm (h := h) P2 * P1)

end AHU.Matrix


