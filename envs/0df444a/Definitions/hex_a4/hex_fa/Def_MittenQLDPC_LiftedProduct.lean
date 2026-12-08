-- Prove2me | Definitions.hex_a4.hex_fa.Def_MittenQLDPC_LiftedProduct
-- name    : MittenQLDPC_LiftedProduct
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:39:42.438503+00:00
-- url     : https://prove2.me/theorems/a4fadf98-d023-5e7f-bb45-9f50cd6407c0
-- title:
--   Lifted product code $\mathrm{LP}(A,B)$: check matrices (A19)-(A20), $k$, $d_x$, $d_z$, $d_Q$, classical $d_A$, $d_B$
-- statement:
--   For $A\in\mathcal R^{r_1\times c_1}$, $B\in\mathcal R^{r_2\times c_2}$ the lifted product code has qubits $((c_1\times c_2)\times G)\sqcup((r_1\times r_2)\times G)$, i.e. $|G|(c_1c_2+r_1r_2)$ qubits, and check matrices $H_X=[L(A\otimes I_{c_2})\mid R(I_{r_1}\otimes B^*)]$ (`lpHX`) and $H_Z=[R(I_{c_1}\otimes B)\mid L(A^*\otimes I_{r_2})]$ (`lpHZ`), the Kronecker products taken over $\mathcal R$ with row-major index order. `qvec V U` $=(b(\operatorname{vec}V),b(\operatorname{vec}U))$. `lpK` $=n-\operatorname{rank}H_X-\operatorname{rank}H_Z$ (in $\mathbb Z$); `lpDX`, `lpDZ`, `lpD` are $d_x=\min\{\operatorname{wt}x:x\in\ker H_Z\setminus\operatorname{rowspace}H_X\}$, $d_z$ and $d_Q=\min(d_x,d_z)$ (G2); `dL A`, `dR B` are the classical distances of $\ker L(A)$, $\ker R(B)$ (G1). All distances are in $\mathbb N\cup\{\infty\}$ with $\min\emptyset=\infty$. `FullRowRank H` means rank $H$ = number of rows.
-- source:
--   arXiv:2607.28795v2, Definition 10, (A19)-(A20), p. 24; (A24)-(A25), p. 25; (G1)-(G2), pp. 59-60

import Mathlib
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_52.hex_08.Def_MittenQLDPC_GroupAlgebra

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

/-!
# The lifted product code `LP(A, B)` (Definition 10) and its code parameters

Bhardwaj et al., arXiv:2607.28795v2, Definition 10, (A19)-(A20), p. 24; (A24)-(A25), p. 25;
(G1)-(G2), pp. 59-60.

For `A ∈ R^{r₁×c₁}` and `B ∈ R^{r₂×c₂}` over `R = F₂[G]` (row index types `m₁, m₂`, column index
types `n₁, n₂`; the paper's `Fin r₁, Fin c₁, …` are instances) the code lives on the qubits
`((n₁ × n₂) × G) ⊕ ((m₁ × m₂) × G)`, i.e. `|G|(c₁c₂ + r₁r₂)` qubits (A24): the first block is
`b(vec V)` for `V ∈ R^{c₁×c₂}`, the second `b(vec U)` for `U ∈ R^{r₁×r₂}`.

* `lpHX A B = [L(A ⊗ I_{c₂}) | R(I_{r₁} ⊗ B*)]` (A19), rows `((m₁ × n₂) × G)`;
* `lpHZ A B = [R(I_{c₁} ⊗ B) | L(A* ⊗ I_{r₂})]` (A20), rows `((n₁ × m₂) × G)`.

Kronecker products are taken over `R` (`Matrix.kronecker`, entry `M_{i i'} N_{j j'}` at
`((i, j), (i', j'))`), which is the row-major index order of `vec` (A27).

Code parameters use the published `ZSZLPCodes` binary-code definitions (row space = `F₂`-span of
the rows; distances in `ℕ∞` with the minimum of the empty set `= ⊤`):
* `lpK A B = n − rank H_X − rank H_Z` (A25), in `ℤ`;
* `lpDX A B = d_x = min{wt x : x ∈ ker H_Z ∖ rowspace H_X}`, `lpDZ A B = d_z` (G2),
  `lpD A B = d_Q = min(d_x, d_z)`;
* `dL A = min{wt u : 0 ≠ u ∈ ker L(A)}`, `dR B = min{wt v : 0 ≠ v ∈ ker R(B)}` (G1).
-/

namespace MittenQLDPC

open ZSZLPCodes

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
  [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]

/-- The qubits of `LP(A, B)`: `(V-block (c₁ × c₂) × G) ⊕ (U-block (r₁ × r₂) × G)`. -/
abbrev LPQubit (m₁ n₁ m₂ n₂ G : Type*) := ((n₁ × n₂) × G) ⊕ ((m₁ × m₂) × G)

/-- `H_X = [L(A ⊗ I_{c₂}) | R(I_{r₁} ⊗ B*)]` (A19). -/
def lpHX (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G)) :
    Matrix ((m₁ × n₂) × G) (LPQubit m₁ n₁ m₂ n₂ G) (ZMod 2) :=
  Matrix.fromCols (matL (A ⊗ₖ (1 : Matrix n₂ n₂ (GA G))))
    (matR ((1 : Matrix m₁ m₁ (GA G)) ⊗ₖ conjT B))

/-- `H_Z = [R(I_{c₁} ⊗ B) | L(A* ⊗ I_{r₂})]` (A20). -/
def lpHZ (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G)) :
    Matrix ((n₁ × m₂) × G) (LPQubit m₁ n₁ m₂ n₂ G) (ZMod 2) :=
  Matrix.fromCols (matR ((1 : Matrix n₁ n₁ (GA G)) ⊗ₖ B))
    (matL (conjT A ⊗ₖ (1 : Matrix m₂ m₂ (GA G))))

/-- The qubit vector `(b(vec V), b(vec U))` of a pair `V ∈ R^{c₁×c₂}`, `U ∈ R^{r₁×r₂}` (Lemma 7). -/
def qvec (V : Matrix n₁ n₂ (GA G)) (U : Matrix m₁ m₂ (GA G)) : LPQubit m₁ n₁ m₂ n₂ G → ZMod 2 :=
  Sum.elim (bvec (vecM V)) (bvec (vecM U))

/-- Number of logical qubits `k = n − rank H_X − rank H_Z` (A25), in `ℤ`. -/
def lpK (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G)) : ℤ := cssDim (lpHX A B) (lpHZ A B)

/-- `d_x` of `LP(A, B)` (G2): least weight of `x ∈ ker H_Z ∖ rowspace H_X` (`⊤` if none). -/
def lpDX (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G)) : ℕ∞ := xDistance (lpHX A B) (lpHZ A B)

/-- `d_z` of `LP(A, B)` (G2): least weight of `z ∈ ker H_X ∖ rowspace H_Z` (`⊤` if none). -/
def lpDZ (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G)) : ℕ∞ := zDistance (lpHX A B) (lpHZ A B)

/-- The distance `d = d_Q = min(d_x, d_z)` of `LP(A, B)` (G2). -/
def lpD (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G)) : ℕ∞ :=
  cssDistance (lpHX A B) (lpHZ A B)

/-- Classical distance `d_A = min{wt u : 0 ≠ u ∈ ker L(A)}` (G1), `⊤` if `ker L(A) = 0`. -/
def dL {m n : Type*} [Fintype n] (A : Matrix m n (GA G)) : ℕ∞ := codeDistance (matL A)

/-- Classical distance `d_B = min{wt v : 0 ≠ v ∈ ker R(B)}` (G1), `⊤` if `ker R(B) = 0`. -/
def dR {m n : Type*} [Fintype n] (B : Matrix m n (GA G)) : ℕ∞ := codeDistance (matR B)

/-- A binary matrix has full row rank: its rank equals its number of rows. -/
def FullRowRank {m n : Type*} [Fintype m] [Fintype n] (H : Matrix m n (ZMod 2)) : Prop :=
  H.rank = Fintype.card m

end MittenQLDPC


