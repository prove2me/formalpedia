-- Prove2me | Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems
-- name    : CoupledMinMaxHardness_Problems
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:28.202481+00:00
-- url     : https://prove2.me/theorems/6200da21-f510-5480-9fd3-7e55582d2244
-- title:
--   Problems 1-10 — encoded instances, promise classes JC and Indep, and the search problems LR-LocalMinMax, GDAFixedPoint, QuasiVI, LinVI
-- statement:
--   The encoded promise search problems (Problems 1-10, pp. 10-13, in the Turing model of p. 24).
--
--   * A **LocalMinMax instance** is $d$, a circuit for $f$ ($2d$ inputs $x,y$, one output), a circuit for $\nabla f$ ($2d$ outputs: $\nabla_xf$ then $\nabla_yf$), rational pieces of $g_1$ and $g_2$, and rationals $\epsilon,\delta,L,G,\nu$. Its base promise: $\epsilon,\delta,L,G>0$, $\nu\ge0$, valid well-behaved circuits, constraint functions with at least one piece and values in $[-1,1]$ on the cube, $f$ $G$-Lipschitz and $L$-smooth with the second circuit its gradient, and $\delta<\sqrt{2\epsilon/L}$. An answer is the code of a rational $(\epsilon,\delta,\nu)$-solution, or $\bot$ when no (real) solution exists.
--   * **LR-LocalMinMax-JC** (Problem 4): base promise, $\nu=0$, jointly convex constraints with $K\neq\emptyset$. **LR-LocalMinMax-Indep** (Problem 5): base promise, $\nu>0$, $K_1(y),K_2(x)\neq\emptyset$ on the cube.
--   * A **GDAFixedPoint instance** has $\alpha,L,G,\nu$ instead of $\epsilon,\delta,L,G,\nu$, the same base promise without the local regime, and answers the codes of rational $\alpha$-approximate fixed points or $\bot$ when none exists. **GDAFixedPoint-JC** (Problem 6) and **-Indep** (Problem 7) are the corresponding classes.
--   * A **QuasiVI instance** is $d,n$, circuits for $F$ ($d$ outputs), $A$ ($nd$ outputs, row by row) and $b$ ($n$ outputs), and rationals $G,L,\epsilon,\nu$; promise: valid circuits, $G,L,\epsilon>0$, $\nu>0$, the promise of Problem 8. Answers are codes of rational solutions. A **Kakutani instance** has circuits for $A$ and $b$ and rationals $L,\nu\ge0$.
--   * A **LinVI instance** is $d$, a rational $D\in[-1,1]^{d\times d}$ and $c\in[-1,1]^d$. "Find a $\rho$-approximation to LinVI" has answers the codes of rational solutions with $\epsilon=\rho$; the restricted version also promises $\|D\|_1,\|D\|_\infty\le1$ and asks only for single-component robustness.
--
--   Each problem is parameterized by an extra predicate on instances, used to state hardness for subclasses (constant parameters, quadratic-linear or bilinear objectives, linear constraints, monotone operators).
--
--   **Formalization Note.** Problems list their parameters "in $\mathbb R_+$"; instance parameters are positive rationals, with $\nu\ge0$ ("$\nu\ge0$", p. 9). The local regime is the printed $\delta<\sqrt{2\epsilon/L}$. The answer $\bot$ is accepted exactly when no real point satisfies the conditions. QuasiVI uses $b:[0,1]^d\to\mathbb R^n$ (see the QuasiVI definition).
-- source:
--   arXiv:2411.03248v3, Problems 1-10, pp. 10-13; Appendix A, pp. 24-25

import Mathlib
import Definitions.hex_e2.hex_72.Def_TetrisHard_Rows_Search
import Definitions.hex_88.hex_b4.Def_CoupledMinMaxHardness_Complexity
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_b5.hex_b1.Def_CoupledMinMaxHardness_MatrixNorm
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax
import Definitions.hex_17.hex_34.Def_CoupledMinMaxHardness_GDA
import Definitions.hex_18.hex_78.Def_CoupledMinMaxHardness_QuasiVI
import Definitions.hex_4d.hex_c8.Def_CoupledMinMaxHardness_LinVI

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-! The encoded search problems of Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3:
LR-LocalMinMax-JC and -Indep, GDAFixedPoint-JC and -Indep (Problems 1-7, pp. 10-12), QuasiVI (Problem 8),
Kakutani (Problem 9) and LinVI (Problem 10, p. 13), in the Turing model of Appendix A (p. 24).
Every instance is a finite object with rational numbers and algebraic circuits (`ACircuit`); its
code is a bit string; the promise of the problem is part of the validity predicate ("we concentrate
on the promise version of our problems", p. 25), and the answers are codes of rational points. -/

/-- A constraint piece with rational data, as given in the input (p. 11, "Function representation":
`{B_j^{(i)}, b_{1,j}^{(i)}, b_{2,j}^{(i)}, c_j^{(i)}}`). -/
structure RPiece (d : ℕ) where
  B : Fin d → Fin d → ℚ
  b1 : Fin d → ℚ
  b2 : Fin d → ℚ
  c : ℚ

/-- The real constraint piece of a rational one. -/
def RPiece.toReal {d : ℕ} (h : RPiece d) : BPiece d where
  B := Matrix.of fun i j => (h.B i j : ℝ)
  b1 := ratPt h.b1
  b2 := ratPt h.b2
  c := (h.c : ℝ)

/-- Binary code of a constraint piece. -/
def encPiece {d : ℕ} (h : RPiece d) : List Bool :=
  encMat h.B ++ encVec h.b1 ++ encVec h.b2 ++ encRat h.c

/-- The circuit input of a point `(x, y) ∈ ℝ^d × ℝ^d`: input `i < d` is `xᵢ`, input `d + i` is
`yᵢ`. -/
def joinInput (d : ℕ) (x y : Fin d → ℝ) : ℕ → ℝ := fun i =>
  if h : i < d then x ⟨i, h⟩ else if h' : i < d + d then y ⟨i - d, by omega⟩ else 0

/-- The circuit input of a point `z ∈ ℝ^d`: input `i < d` is `zᵢ`. -/
def vecInput (d : ℕ) (z : Fin d → ℝ) : ℕ → ℝ := fun i =>
  if h : i < d then z ⟨i, h⟩ else 0

/-- The common data of LocalMinMax and GDAFixedPoint instances (Problems 1 and 3, pp. 10-11): the
dimension `d`, a circuit for `f` (`2d` inputs, one output), a circuit for `∇f` (`2d` inputs, `2d`
outputs: `∇ₓf` then `∇_y f`), and the pieces of `g₁` and `g₂` (Equation (4)). -/
structure MMCore where
  d : ℕ
  f : ACircuit
  grad : ACircuit
  g1 : List (RPiece d)
  g2 : List (RPiece d)

/-- The payoff and gradient computed by the circuits. -/
noncomputable def MMCore.toFun (I : MMCore) : MMFun I.d where
  f x y := I.f.eval (joinInput I.d x y) 0
  gx x y i := I.grad.eval (joinInput I.d x y) i.val
  gy x y i := I.grad.eval (joinInput I.d x y) (I.d + i.val)

/-- The real pieces of `g₁`. -/
def MMCore.c1 (I : MMCore) : List (BPiece I.d) :=
  I.g1.map RPiece.toReal

/-- The real pieces of `g₂`. -/
def MMCore.c2 (I : MMCore) : List (BPiece I.d) :=
  I.g2.map RPiece.toReal

/-- Binary code of the common data. -/
def MMCore.enc (I : MMCore) : List Bool :=
  encNat I.d ++ encCircuit I.f ++ encCircuit I.grad ++ encList encPiece I.g1 ++
    encList encPiece I.g2

/-- Validity of the common data for the constants `G, L`: well-behaved circuits of the right
arities, constraint functions with at least one piece and values in `[−1, 1]` on the cube
(p. 8), and the promise that `f` is `G`-Lipschitz and `L`-smooth with the second circuit its
gradient (p. 11, "Promises"). -/
def MMCore.Valid (I : MMCore) (G L : ℝ) : Prop :=
  I.f.Valid (I.d + I.d) 1 ∧ I.grad.Valid (I.d + I.d) (I.d + I.d) ∧
  ConstraintOK I.c1 ∧ ConstraintOK I.c2 ∧ I.toFun.Promise G L

/-- Jointly convex constraints with a nonempty polytope `K` (Problems 4 and 6, p. 12). -/
def MMCore.JC (I : MMCore) : Prop :=
  IsJointlyConvex I.c1 I.c2 ∧ (JointSet I.c1).Nonempty

/-- The nonemptiness promise of the independent-constraint classes (Problems 5 and 7, p. 12). -/
def MMCore.Indep (I : MMCore) : Prop :=
  IndepNonempty I.c1 I.c2

/-- All pieces of `g₁` and `g₂` are linear ("linear constraints", Theorem 3.2, p. 14). -/
def MMCore.LinearConstraints (I : MMCore) : Prop :=
  (∀ h ∈ I.c1, h.IsLinear) ∧ (∀ h ∈ I.c2, h.IsLinear)

/-- Code of an answer of LocalMinMax or GDAFixedPoint: a rational pair `(x, y)`, or `⊥`. -/
def encAnsPair {d : ℕ} : Option ((Fin d → ℚ) × (Fin d → ℚ)) → List Bool
  | none => [false]
  | some p => true :: (encVec p.1 ++ encVec p.2)

/-- An instance of LocalMinMax (Problem 1, p. 10): the common data and the rationals
`ϵ, δ, L, G, ν`. -/
structure LMMInst extends MMCore where
  ε : ℚ
  δ : ℚ
  L : ℚ
  G : ℚ
  ν : ℚ

/-- Binary code of a LocalMinMax instance. -/
def LMMInst.enc (I : LMMInst) : List Bool :=
  I.toMMCore.enc ++ encRat I.ε ++ encRat I.δ ++ encRat I.L ++ encRat I.G ++ encRat I.ν

/-- The promise of LR-LocalMinMax (Problems 1-2, p. 10): `ϵ, δ, L, G > 0`, `ν ≥ 0`, valid data, and
the local regime `δ < √(2ϵ/L)`. -/
def LMMInst.Base (I : LMMInst) : Prop :=
  0 < I.ε ∧ 0 < I.δ ∧ 0 < I.L ∧ 0 < I.G ∧ 0 ≤ I.ν ∧ I.toMMCore.Valid I.G I.L ∧
    LocalRegime I.ε I.δ I.L

/-- `(x, y)` is an `(ϵ, δ, ν)`-solution of the instance. -/
def LMMInst.IsSol (I : LMMInst) (x y : Fin I.d → ℝ) : Prop :=
  IsLocalSol I.toFun I.c1 I.c2 I.ε I.δ I.ν x y

/-- The answers of LocalMinMax (p. 10): a rational solution, or `⊥` if no solution exists. -/
def LMMInst.Answer (I : LMMInst) (t : List Bool) : Prop :=
  (∃ x y : Fin I.d → ℚ, t = encAnsPair (some (x, y)) ∧ I.IsSol (ratPt x) (ratPt y)) ∨
  (t = encAnsPair (d := I.d) none ∧ ¬ ∃ x y : Fin I.d → ℝ, I.IsSol x y)

/-- The class LR-LocalMinMax-JC (Problem 4, p. 12): jointly convex constraints, `K ≠ ∅`, `ν = 0`,
`δ < √(2ϵ/L)`. -/
def LMMInst.JCValid (I : LMMInst) : Prop :=
  I.Base ∧ I.ν = 0 ∧ I.toMMCore.JC

/-- The class LR-LocalMinMax-Indep (Problem 5, p. 12): `ν > 0`, `δ < √(2ϵ/L)`, and `K₁(y) ≠ ∅`,
`K₂(x) ≠ ∅` for all `x, y ∈ [0,1]^d`. -/
def LMMInst.IndepValid (I : LMMInst) : Prop :=
  I.Base ∧ 0 < I.ν ∧ I.toMMCore.Indep

/-- The search problem LR-LocalMinMax-JC restricted to the instances satisfying `P`. -/
def lrLocalMinMaxJC (P : LMMInst → Prop) : TetrisHard.Rows.SearchProblem :=
  mkProblem LMMInst.enc (fun I => I.JCValid ∧ P I) LMMInst.Answer

/-- The search problem LR-LocalMinMax-Indep restricted to the instances satisfying `P`. -/
def lrLocalMinMaxIndep (P : LMMInst → Prop) : TetrisHard.Rows.SearchProblem :=
  mkProblem LMMInst.enc (fun I => I.IndepValid ∧ P I) LMMInst.Answer

/-- An instance of GDAFixedPoint (Problem 3, p. 11): the common data and the rationals
`α, L, G, ν`. -/
structure GDAInst extends MMCore where
  α : ℚ
  L : ℚ
  G : ℚ
  ν : ℚ

/-- Binary code of a GDAFixedPoint instance. -/
def GDAInst.enc (I : GDAInst) : List Bool :=
  I.toMMCore.enc ++ encRat I.α ++ encRat I.L ++ encRat I.G ++ encRat I.ν

/-- The promise of GDAFixedPoint (p. 11): `α, L, G > 0`, `ν ≥ 0`, valid data. -/
def GDAInst.Base (I : GDAInst) : Prop :=
  0 < I.α ∧ 0 < I.L ∧ 0 < I.G ∧ 0 ≤ I.ν ∧ I.toMMCore.Valid I.G I.L

/-- `(x, y)` is an `α`-approximate fixed point of the instance. -/
def GDAInst.IsSol (I : GDAInst) (x y : Fin I.d → ℝ) : Prop :=
  IsGDAFixed I.toFun I.c1 I.c2 I.ν I.α x y

/-- The answers of GDAFixedPoint (p. 11): a rational solution, or `⊥` if no solution exists. -/
def GDAInst.Answer (I : GDAInst) (t : List Bool) : Prop :=
  (∃ x y : Fin I.d → ℚ, t = encAnsPair (some (x, y)) ∧ I.IsSol (ratPt x) (ratPt y)) ∨
  (t = encAnsPair (d := I.d) none ∧ ¬ ∃ x y : Fin I.d → ℝ, I.IsSol x y)

/-- The class GDAFixedPoint-JC (Problem 6, p. 12): jointly convex constraints, `K ≠ ∅`, `ν = 0`. -/
def GDAInst.JCValid (I : GDAInst) : Prop :=
  I.Base ∧ I.ν = 0 ∧ I.toMMCore.JC

/-- The class GDAFixedPoint-Indep (Problem 7, p. 12): `ν > 0` and `K₁(y) ≠ ∅`, `K₂(x) ≠ ∅` for all
`x, y ∈ [0,1]^d`. -/
def GDAInst.IndepValid (I : GDAInst) : Prop :=
  I.Base ∧ 0 < I.ν ∧ I.toMMCore.Indep

/-- The search problem GDAFixedPoint-JC restricted to the instances satisfying `P`. -/
def gdaFixedPointJC (P : GDAInst → Prop) : TetrisHard.Rows.SearchProblem :=
  mkProblem GDAInst.enc (fun I => I.JCValid ∧ P I) GDAInst.Answer

/-- The search problem GDAFixedPoint-Indep restricted to the instances satisfying `P`. -/
def gdaFixedPointIndep (P : GDAInst → Prop) : TetrisHard.Rows.SearchProblem :=
  mkProblem GDAInst.enc (fun I => I.IndepValid ∧ P I) GDAInst.Answer

/-- An instance of QuasiVI (Problem 8, p. 13): dimensions `d, n`, circuits for `F` (`d` inputs, `d`
outputs), `A` (`d` inputs, `n·d` outputs, row by row) and `b` (`d` inputs, `n` outputs), and the
rationals `G, L, ϵ, ν`. -/
structure QVIInst where
  d : ℕ
  n : ℕ
  F : ACircuit
  A : ACircuit
  b : ACircuit
  G : ℚ
  L : ℚ
  ε : ℚ
  ν : ℚ

/-- The operator and the correspondence data computed by the circuits. -/
noncomputable def QVIInst.toFun (I : QVIInst) : QVIFun I.d I.n where
  F z i := I.F.eval (vecInput I.d z) i.val
  A z := Matrix.of fun i j => I.A.eval (vecInput I.d z) (i.val * I.d + j.val)
  b z i := I.b.eval (vecInput I.d z) i.val

/-- Binary code of a QuasiVI instance. -/
def QVIInst.enc (I : QVIInst) : List Bool :=
  encNat I.d ++ encNat I.n ++ encCircuit I.F ++ encCircuit I.A ++ encCircuit I.b ++
    encRat I.G ++ encRat I.L ++ encRat I.ε ++ encRat I.ν

/-- The promise of Problem 8 except the sign of `ν`: well-behaved circuits of the right arities,
`G, L, ϵ > 0`, `F` `G`-Lipschitz, `A` and `b` `L`-Lipschitz, `Q(z) ≠ ∅` for all `z ∈ [0,1]^d`. -/
def QVIInst.Promised (I : QVIInst) : Prop :=
  I.F.Valid I.d I.d ∧ I.A.Valid I.d (I.n * I.d) ∧ I.b.Valid I.d I.n ∧
  0 < I.G ∧ 0 < I.L ∧ 0 < I.ε ∧ I.toFun.Promise I.G I.L

/-- The promise of Problem 8 (QuasiVI): `Promised` and `ν > 0`. -/
def QVIInst.Valid (I : QVIInst) : Prop :=
  I.Promised ∧ 0 < I.ν

/-- The answers of QuasiVI: codes of rational solutions. -/
def QVIInst.Answer (I : QVIInst) (t : List Bool) : Prop :=
  ∃ z : Fin I.d → ℚ, t = encVec z ∧ I.toFun.IsSol I.ε I.ν (ratPt z)

/-- The search problem QuasiVI restricted to the instances satisfying `P`. -/
def quasiVI (P : QVIInst → Prop) : TetrisHard.Rows.SearchProblem :=
  mkProblem QVIInst.enc (fun I => I.Valid ∧ P I) QVIInst.Answer

/-- An instance of Kakutani (Problem 9, p. 13): dimensions `d, n`, circuits for `A` and `b`, and the
rationals `L, ν`. -/
structure KakInst where
  d : ℕ
  n : ℕ
  A : ACircuit
  b : ACircuit
  L : ℚ
  ν : ℚ

/-- The correspondence data computed by the circuits (the operator is unused and set to `0`). -/
noncomputable def KakInst.toFun (I : KakInst) : QVIFun I.d I.n where
  F _ := 0
  A z := Matrix.of fun i j => I.A.eval (vecInput I.d z) (i.val * I.d + j.val)
  b z i := I.b.eval (vecInput I.d z) i.val

/-- The promise of Problem 9: well-behaved circuits of the right arities, `L, ν ≥ 0`, `A` and `b`
`L`-Lipschitz, and `Q(z) ≠ ∅` for all `z ∈ [0,1]^d`. -/
def KakInst.Promised (I : KakInst) : Prop :=
  I.A.Valid I.d (I.n * I.d) ∧ I.b.Valid I.d I.n ∧ 0 ≤ I.L ∧ 0 ≤ I.ν ∧
  I.toFun.KakutaniPromise I.L

/-- An instance of LinVI (Problem 10, p. 13): a rational matrix `D` and vector `c`. -/
structure LinVIInst where
  d : ℕ
  D : Fin d → Fin d → ℚ
  c : Fin d → ℚ

/-- The real matrix `D`. -/
def LinVIInst.Dm (I : LinVIInst) : Matrix (Fin I.d) (Fin I.d) ℝ :=
  Matrix.of fun i j => (I.D i j : ℝ)

/-- Binary code of a LinVI instance. -/
def LinVIInst.enc (I : LinVIInst) : List Bool :=
  encNat I.d ++ encMat I.D ++ encVec I.c

/-- The input format of LinVI: `D ∈ [−1, 1]^{d×d}`, `c ∈ [−1, 1]^d`. -/
def LinVIInst.Valid (I : LinVIInst) : Prop :=
  (∀ i j, I.D i j ∈ Set.Icc (-1 : ℚ) 1) ∧ ∀ i, I.c i ∈ Set.Icc (-1 : ℚ) 1

/-- The search problem "find a `ρ`-approximation to LinVI" (Problem 10 with `ϵ = ρ`). -/
def linVI (ρ : ℝ) : TetrisHard.Rows.SearchProblem :=
  mkProblem LinVIInst.enc LinVIInst.Valid
    (fun I t => ∃ z : Fin I.d → ℚ, t = encVec z ∧ IsLinVISol I.Dm (ratPt I.c) ρ (ratPt z))

/-- The restricted LinVI of Theorem 3.4 (p. 15): instances with `∥D∥₁ ≤ 1` and `∥D∥∞ ≤ 1`, answers
robust to single-component deviations at accuracy `ρ`. -/
def linVICoord (ρ : ℝ) : TetrisHard.Rows.SearchProblem :=
  mkProblem LinVIInst.enc (fun I => I.Valid ∧ norm1 I.Dm ≤ 1 ∧ normInf I.Dm ≤ 1)
    (fun I t => ∃ z : Fin I.d → ℚ, t = encVec z ∧ IsLinVICoordSol I.Dm (ratPt I.c) ρ (ratPt z))

end CoupledMinMaxHardness


