-- Prove2me | Definitions.hex_b1.hex_98.Def_FourBlockIP_Thm2_FrameworkInstance
-- name    : FourBlockIP_Thm2_FrameworkInstance
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:11:30.994193+00:00
-- url     : https://prove2.me/theorems/b1980e3e-e938-5594-a9c5-fd96c6719385
-- title:
--   Framework instance of a 4-block IP (proof of Theorem 2)
-- statement:
--   The framework instance associated with a 4-block integer program in the proof of Theorem 2.
--
--   Let $I$ be a 4-block instance with global variables $x_0\in\mathbb Z^p$, local variables $x_i\in\mathbb Z^t$ ($i\in[n]$), global constraints $A_0x_0+\sum_iB_ix_i=b_0$ ($r$ rows), local constraints $C_ix_0+D_ix_i=b_i$ ($s$ rows each) and bounds $l\le x\le u$. Following the proof of Theorem 2, set
--
--   $$C=\begin{pmatrix}A_0\\ C_1\\ \vdots\\ C_n\end{pmatrix},\qquad A=\begin{pmatrix}B_1&\cdots&B_n\\ D_1&&\\ &\ddots&\\ &&D_n\end{pmatrix},\qquad b=\begin{pmatrix}b_0\\ b_1\\ \vdots\\ b_n\end{pmatrix}.$$
--
--   Rows are indexed by $\mathrm{Fin}(r+ns)$ with row $r+is+q$ the $q$-th local row of block $i$, and the $tn$ columns of $A$ by $\mathrm{Fin}(nt)$ with column $it+j$ the $j$-th variable of block $i$.
--
--   1. `fwA`, `fwC`, `fwb` are $A$, $C$ and $b$.
--   2. `fwl`, `fwu` are the $n$-fold bounds $\hat l,\hat u$.
--   3. `fwV`, `fww` encode the global bounds $l_0\le y\le u_0$ as $Vy\le w$ with $\ell=2p$ constraints.
--   4. `fwCenter`, `fwRho` are the center $(l_0+u_0)/2$ of the global box and a radius $\rho=\|u_0-l_0\|_\infty/2+1$ of a box containing it.
--   5. For an objective $f$ on all variables, `fwG` is the global part $g(y)=f(y,0)-f(0,0)$ and `fwF` is the $n$-fold part $x\mapsto f(0,x)$. For separable $f$ one has $f(y,x)=g(y)+f(0,x)$.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 9, proof of Theorem 2: constraint matrices C = [A_0; C_1; ...; C_n], A = [B_1 ... B_n; D_1, ..., D_n], global bounds in Vy ≤ w with ℓ = 2p, ρ ≤ ‖u_0 − l_0‖∞.

import Mathlib
import Definitions.hex_4e.hex_b3.Def_FourBlockIP_FPT_Data

namespace FourBlockIP.Thm2

open FourBlockIP.FPT

/-- Row index of the stacked system: the first `r` rows are the global rows,
row `r + i*s + q` is local row `q` of block `i`. -/
def rowIdx (I : Instance) (a : Fin (I.r + I.n * I.s)) : Fin I.r ⊕ (Fin I.n × Fin I.s) :=
  (finSumFinEquiv.symm a).map id finProdFinEquiv.symm

/-- Column `i*t + j` of the n-fold part is local variable `j` of block `i`. -/
def colIdx (I : Instance) (c : Fin (I.n * I.t)) : Fin I.n × Fin I.t :=
  finProdFinEquiv.symm c

/-- The n-fold matrix `A = [B_1 ⋯ B_n; D_1, …, D_n]` of the proof of Theorem 2. -/
def fwA (I : Instance) : Matrix (Fin (I.r + I.n * I.s)) (Fin (I.n * I.t)) ℤ := fun a c =>
  match rowIdx I a with
  | .inl q => I.B (colIdx I c).1 q (colIdx I c).2
  | .inr (i, q) => if i = (colIdx I c).1 then I.D i q (colIdx I c).2 else 0

/-- The global-variable matrix `C = [A_0; C_1; …; C_n]`. -/
def fwC (I : Instance) : Matrix (Fin (I.r + I.n * I.s)) (Fin I.p) ℤ := fun a j =>
  match rowIdx I a with
  | .inl q => I.A0 q j
  | .inr (i, q) => I.C i q j

/-- The right-hand side `b = (b_0, b_1, …, b_n)`. -/
def fwb (I : Instance) : Fin (I.r + I.n * I.s) → ℤ := fun a =>
  match rowIdx I a with
  | .inl q => I.b0 q
  | .inr (i, q) => I.bi i q

/-- Lower bounds of the n-fold variables. -/
def fwl (I : Instance) : Fin (I.n * I.t) → ℤ := fun c => I.l (.inr (colIdx I c))

/-- Upper bounds of the n-fold variables. -/
def fwu (I : Instance) : Fin (I.n * I.t) → ℤ := fun c => I.u (.inr (colIdx I c))

/-- `V y ≤ w` encodes `l_0 ≤ y ≤ u_0` with `2p` constraints: rows `k` give `y_k ≤ (u_0)_k`,
rows `p + k` give `-y_k ≤ -(l_0)_k`. -/
def fwV (I : Instance) : Matrix (Fin (I.p + I.p)) (Fin I.p) ℝ := fun a j =>
  match finSumFinEquiv.symm a with
  | .inl k => if k = j then 1 else 0
  | .inr k => if k = j then -1 else 0

def fww (I : Instance) : Fin (I.p + I.p) → ℝ := fun a =>
  match finSumFinEquiv.symm a with
  | .inl k => (I.u (.inl k) : ℝ)
  | .inr k => -(I.l (.inl k) : ℝ)

/-- Center of the global box. -/
noncomputable def fwCenter (I : Instance) : Fin I.p → ℝ := fun j =>
  ((I.l (.inl j) : ℝ) + (I.u (.inl j) : ℝ)) / 2

/-- Radius of the global box (plus one, to be positive). -/
noncomputable def fwRho (I : Instance) : ℝ :=
  (domainLength (fun j : Fin I.p => I.l (.inl j)) (fun j => I.u (.inl j)) : ℝ) / 2 + 1

/-- Global part of a separable objective: `g(y) = f(y,0) - f(0,0)`. -/
noncomputable def fwG (I : Instance) (f : (Var I → ℝ) → ℝ) : (Fin I.p → ℝ) → ℝ :=
  fun y => f (Sum.elim y (fun _ => 0)) - f (fun _ => 0)

/-- n-fold part of a separable objective: `x ↦ f(0,x)`. -/
noncomputable def fwF (I : Instance) (f : (Var I → ℝ) → ℝ) : (Fin (I.n * I.t) → ℝ) → ℝ :=
  fun x => f (Sum.elim (fun _ => 0) (fun ij => x (finProdFinEquiv ij)))

end FourBlockIP.Thm2


