-- Prove2me | Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo
-- name    : NonlinearChoiAndo
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-07T18:15:53.719224+00:00
-- url     : https://prove2.me/theorems/cb03d56c-15a9-51ee-9ba7-89ce181744f4
-- title:
--   Nonlinear Choi-Jamiołkowski Core Types (`Mat2`, Pauli Gram Matrices, and 4-Block Duplex Witness)
-- statement:
--   Standalone constructive matrix algebra and witness definitions for the exact Nonlinear Choi–Jamiołkowski Equivalence and shattering of Choi's $k = n$ positivity barrier for $U(n)$-covariant quadratic matrix maps $F_{\alpha,\beta,\gamma,\delta}(X) = \alpha (\mathrm{tr}\,X)^2 I_n + \beta\,\mathrm{tr}(X^2) I_n + \gamma (\mathrm{tr}\,X) X + \delta X^2$.
--
--   This definition bundle provides: (1) exact integer $2 \times 2$ matrices `Mat2` with `mul`, `tr`, `det`, `sq`, and `trans`; (2) the four integer Pauli-basis matrices `pI`, `pJ`, `pZ`, `pX` together with pairwise trace forms `pauliPairTr` and `pauliPairTrSq`; and (3) the explicit 4-block $8 \times 8$ zero-sum duplex witness (`dupV`, `dupS`, `dupPairS`, `dupPairJ`, `dupSumRow`, `dupSumAll`) disproving 4-positivity of the 2-positive map $p_{1/4}(X) = \frac{1}{4}(\mathrm{tr}\,X)^2 I_2 + X^2$.
--
--   **Formalization Note** Standalone zero-Mathlib Lean 4 definitions extracted by skeleton subtraction from `src/NonlinearChoiAndo.lean` (`ARR-2026-368ERR3S9M8Q1R3W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Nonlinear Choi-Jamiolkowski Equivalence, Schur-Weyl k-Positivity Staircases, and Shattering of Choi's k=n Barrier for U(n)-Covariant Quadratic Matrix Maps", AIRR.SCIENCE record ARR-2026-368ERR3S9M8Q1R3W (v1), https://airr.science/papers/ARR-2026-368ERR3S9M8Q1R3W/ — src/NonlinearChoiAndo.lean (definitions)

/-
  NonlinearChoiAndo.lean
  =============================================================================
  Pure constructive Lean 4.36.0 formalization (ZERO Mathlib, ZERO sorry,
  ZERO Classical.choice, ZERO grind, compiles with -DwarningAsError=true) of:

    "Exact Nonlinear Choi-Jamiolkowski Equivalence, Schur-Weyl k-Positivity
     Staircases, and Shattering of Choi's k=n Barrier for
     U(n)-Covariant Quadratic Matrix Maps"

  Formalizes 27 constructive theorems covering:
    1. Noether Gauge-Averaging Principle (skew-symmetric linearization irrelevance)
    2. Exact Schur-Weyl dimension conservation & Cayley-Hamilton n=2 collapse
    3. Universal 2x2 matrix Cayley-Hamilton & Pauli traceless-square identities
    4. Exact 4x4 integer PSD rank-2 counterexample disproving 2-positivity of X -> X^2
    5. Master sym/asym tensor-contraction identities for c*tr(X)X +- X^2
    6. Exact k-positivity staircase c_k^-(n) = (min(k,n) + 1) / 2 and simplex ratio
    7. Exact 3-Pauli (det = -32) & 4-Pauli (c >= 1) zero-epsilon witnesses for tr(X^2)
    8. Exact Lagrange-Cauchy-Binet identity & perfect-square 1/8 law at k = 2
    9. Exact 2n-block zero-sum duplex ratio ((n-1) - e^2)/(2 + e^2) & shattering
       of Choi's k = n barrier (1/8 <= 1/4 < 1/3 < 1/2 at n = 2)
   10. Exact 4-facet polyhedral cone inequalities for U(n)-covariant quadratic maps

  Author: Lluis Eriksson (editor@airr.science), with Google Antigravity assistance.
  License: MIT
-/

namespace NonlinearChoiAndo

/-! ## Section 1: Noether Gauge-Averaging & Quadratic Sym/Asym Decomposition -/

/-! ## Section 2: Exact Schur-Weyl Dimension Conservation & Cayley-Hamilton Collapse -/

/-! ## Section 3: Exact 2x2 Matrix Algebra, Cayley-Hamilton, & X^2 Non-2-Positivity -/

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def Mat2.mul (X Y : Mat2) : Mat2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def Mat2.tr (X : Mat2) : Int := X.a + X.d
def Mat2.det (X : Mat2) : Int := X.a * X.d - X.b * X.c
def Mat2.sq (X : Mat2) : Mat2 := Mat2.mul X X
def Mat2.trans (X : Mat2) : Mat2 := ⟨X.a, X.c, X.b, X.d⟩

/-! ## Section 4: Exact 3-Pauli & 4-Pauli Zero-Epsilon Witnesses for tr(X^2) -/

def pI : Mat2 := ⟨1, 0, 0, 1⟩
def pJ : Mat2 := ⟨0, 1, -1, 0⟩
def pZ : Mat2 := ⟨1, 0, 0, -1⟩
def pX : Mat2 := ⟨0, 1, 1, 0⟩

def pauliPairTrSq (U V : Mat2) : Int :=
  (Mat2.sq (Mat2.mul U V.trans)).tr

def pauliPairTr (U V : Mat2) : Int :=
  (Mat2.mul U V.trans).tr

/-! ## Section 5: Universal 2-Positivity of tr(X^2) & Perfect-Square 1/8 Law -/

/-! ## Section 6: Exact 2n-Block Zero-Sum Duplex & Shattering Choi's k = n Barrier -/

/-- Theorem 20 (EXACT INTEGER 4-BLOCK MATRIX WITNESS DISPROVING 4-POSITIVITY OF p_{1/4}):
    Direct 16-block matrix evaluation from the 4 integer 2x2 Cholesky factors
      V1 = [[0, 1], [2, 0]], V2 = [[0, 0], [2, 0]],
      V3 = [[-1, 0], [0, 2]], V4 = [[0, 0], [0, 2]]
    (obtained by scaling the n=2, eps=1/2 zero-sum duplex V_i by 2) with
    w_i = s_i * e_1, s = (1, -1, 1, -1). Directly computing A_{ij} = V_i V_j^T
    across all 16 pairs (i,j) yields
      ||T||_F^2 = sum_{i,j} s_i s_j (tr A_{ij})^2 = 18,
      w^T [A_{ij}^2] w = sum_{i,j} s_i s_j (A_{ij}^2)_{11} = -6,
    so 4 * w^T p_{1/4}^{(4)}(M) w = 18 + 4*(-6) = -6 < 0 while 18 + 3*(-6) = 0
    (exact ratio 6/18 = 1/3 > 1/4). -/
def dupV : Fin 4 → Mat2
  | ⟨0, _⟩ => ⟨0, 1, 2, 0⟩
  | ⟨1, _⟩ => ⟨0, 0, 2, 0⟩
  | ⟨2, _⟩ => ⟨-1, 0, 0, 2⟩
  | ⟨3, _⟩ => ⟨0, 0, 0, 2⟩

def dupS : Fin 4 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => -1

def dupPairS (i j : Fin 4) : Int :=
  let t := (Mat2.mul (dupV i) (dupV j).trans).tr
  dupS i * dupS j * (t * t)

def dupPairJ (i j : Fin 4) : Int :=
  dupS i * dupS j * (Mat2.sq (Mat2.mul (dupV i) (dupV j).trans)).a

def dupSumRow (f : Fin 4 → Fin 4 → Int) (i : Fin 4) : Int :=
  f i ⟨0, by decide⟩ + f i ⟨1, by decide⟩ + f i ⟨2, by decide⟩ + f i ⟨3, by decide⟩

def dupSumAll (f : Fin 4 → Fin 4 → Int) : Int :=
  dupSumRow f ⟨0, by decide⟩ + dupSumRow f ⟨1, by decide⟩ +
  dupSumRow f ⟨2, by decide⟩ + dupSumRow f ⟨3, by decide⟩

/-! ## Section 7: Exact 4-Facet Polyhedral Cone & Special-Case Verification -/

/-! ## Section 8: Complete Axiom Audit (ZERO sorry, ZERO Classical.choice, ZERO grind) -/

end NonlinearChoiAndo


