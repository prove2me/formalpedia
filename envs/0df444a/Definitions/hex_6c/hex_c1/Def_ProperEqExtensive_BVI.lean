-- Prove2me | Definitions.hex_6c.hex_c1.Def_ProperEqExtensive_BVI
-- name    : ProperEqExtensive_BVI
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T07:02:50.108863+00:00
-- url     : https://prove2.me/theorems/6cc1e142-9960-519b-9367-9598c08acfc8
-- title:
--   Box-constrained affine variational inequalities (BVI)
-- statement:
--   Box-constrained affine variational inequalities (BVI).
--
--   An instance in $m\ge1$ variables is a rational matrix $M\in\mathbb Q^{m\times m}$, not necessarily symmetric, and a vector $c\in\mathbb Q^m$. They define the affine map
--
--   $$
--   F(z)=Mz+c,\qquad F(z)_i=\sum_{j=1}^m M_{ij}z_j+c_i .
--   $$
--
--   A solution is a rational point $z\in[0,1]^m$ such that for every coordinate $i$,
--
--   $$
--   z_i>0\ \Rightarrow\ F(z)_i\le 0,\qquad z_i<1\ \Rightarrow\ F(z)_i\ge 0 .
--   $$
--
--   Equivalently, $z$ solves the variational inequality $F(z)^{\top}(y-z)\ge0$ for all $y\in[0,1]^m$. When $M$ is symmetric these are exactly the KKT points of the box-constrained quadratic program $\min \tfrac12 z^{\top}Mz+c^{\top}z$. For general $M$ the problem is a box-constrained linear complementarity problem: every instance has a solution by Brouwer's theorem, and the problem is PPAD-complete.
--
--   The definition provides the instance structure, its binary code (same format as the platform's quadratic-program code `encQuadratic`), the affine map $F$, and the search problem `bviSearch` whose answers are codes of exact rational solutions.
-- source:
--   Etessami and Yannakakis 2010 (Linear-FIXP, LCP formulations); Fearnley, Goldberg, Hollender, Savani 2024 (box-constrained QP KKT, Definition 2.1); used for arXiv:2602.10096v1 Theorem 5.7(4)

import Mathlib
import Definitions.hex_37.hex_c6.Def_NetworkEquilibriumCLS_LinearNash_Encoding

noncomputable section

namespace ProperEqExtensive.BVI

open NetworkEquilibriumCLS.LinearNash

/-- A box-constrained affine variational inequality (BVI) in `m` variables: a rational matrix `M`
(not necessarily symmetric) and a rational vector `c`, defining the affine map `F(z) = Mz + c`. -/
structure Inst (m : ℕ) where
  M : Fin m → Fin m → ℚ
  c : Fin m → ℚ

/-- Code of a BVI instance, in the same format as `encQuadratic`: dimension, rows, vector. -/
def enc {m : ℕ} (p : Inst m) : List Bool :=
  encNat m ++ encList (encList encRat) (List.ofFn (fun i => List.ofFn (p.M i))) ++ encVector p.c

/-- The affine map `F(z)_i = ∑_j M_ij z_j + c_i`. -/
def F {m : ℕ} (p : Inst m) (z : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ j, (p.M i j : ℝ) * z j + p.c i

/-- The BVI search problem: find an exact rational solution `z ∈ [0,1]^m` of the box-constrained
affine variational inequality, i.e. for every `i`, `z_i > 0 ⇒ F(z)_i ≤ 0` and
`z_i < 1 ⇒ F(z)_i ≥ 0`. -/
def bviSearch : SearchProblem where
  valid x := ∃ m, 0 < m ∧ ∃ p : Inst m, enc p = x
  answer x y := ∃ m, 0 < m ∧ ∃ p : Inst m, enc p = x ∧
    ∃ z : Fin m → ℚ, encVector z = y ∧ BoxSigns (F p (fun i => (z i : ℝ))) (fun i => (z i : ℝ)) 0

end ProperEqExtensive.BVI


