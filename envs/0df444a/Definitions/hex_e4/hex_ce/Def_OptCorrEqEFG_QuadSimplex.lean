-- Prove2me | Definitions.hex_e4.hex_ce.Def_OptCorrEqEFG_QuadSimplex
-- name    : OptCorrEqEFG_QuadSimplex
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:11:14.823536+00:00
-- url     : https://prove2.me/theorems/e4ceb611-9b4d-5a73-ada8-e018c948ac40
-- title:
--   Quadratic systems on the corner simplex
-- statement:
--   Quadratic systems on the corner simplex and their homogenisation into bilinear systems on two simplices.
--
--   A system $S$ consists of integer coefficients $(a_t)_{ij}$, $t=1,\dots,k$, $i,j\in\{0,\dots,n-1\}$. For $x$ in the probability simplex $\Delta_n$, write $\hat x=(1,x_1,\dots,x_{n-1})$: coordinate $0$ of $x$ is a slack, and in the equations index $0$ denotes the constant $1$.
--
--   1. **Corner-simplex feasibility** asks for $x\in\Delta_n$ with $\sum_{i,j}(a_t)_{ij}\hat x_i\hat x_j=0$ for every $t$. The corresponding language consists of the codes of feasible systems with $n,k>0$.
--   2. **Homogenisation** produces a bilinear system with $k+n$ equations. Equation $t\le k$ has coefficients $\sum_{i,j}(a_t)_{ij}\,\phi_{ia}\phi_{jb}$, where $\phi_{ia}=1$ if $i=0$ or $i=a$ and $0$ otherwise, so that $\sum_a\phi_{ia}x_a=\hat x_i$ on the simplex. The remaining $n$ equations have coefficients $[r=a]-[r=b]$, giving $x_r\sum_b y_b-y_r\sum_a x_a$.
--
--   These are the intermediate problems of the reduction from the existential theory of the reals to bilinear feasibility on two simplices.
-- source:
--   Berthelsen and Hansen, On the Computational Complexity of Decision Problems about Multi-Player Nash Equilibria, https://arxiv.org/abs/2001.05196, Lemma 1 and the proof of Proposition 2, pp. 6-7

import Definitions.hex_7b.hex_ce.Def_OptCorrEqEFG_BilinearGame

set_option autoImplicit false
namespace OptCorrEqEFG.QuadSimplex
open BilinearGame

/-- Coordinate zero holds the slack of the corner simplex. In the polynomial it denotes the constant one. -/
def withOne {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ := if i.val=0 then 1 else x i

/-- Coefficients are stored with indices for the constant and for each nonconstant variable. -/
def Feasible (S : System) : Prop :=
  ∃ x : Fin S.n → ℝ, AGT.IsLottery x ∧ ∀ t, value S t (withOne x) (withOne x) = 0

def language : Set (List Bool) := {w | ∃ S : System, 0<S.n ∧ 0<S.k ∧ code S=w ∧ Feasible S}

/-- Linear coordinate forms on the simplex. Summing all coordinates represents the constant. -/
def factor (i a : ℕ) : ℤ := if i=0 ∨ i=a then 1 else 0

/-- Homogenized coefficients of the original quadratic equation. -/
def lifted (S : System) (t : Fin S.k) (a b : Fin S.n) : ℤ :=
  ∑ i, ∑ j, S.a t i j * factor i.val a.val * factor j.val b.val

/-- Coefficients of the bilinear expression for the difference between the two copies of coordinate r. -/
def difference (r a b : ℕ) : ℤ := (if r=a then 1 else 0) - (if r=b then 1 else 0)

def toBilinear (S : System) : System where
  n := S.n
  k := S.k+S.n
  a r i j := (finSumFinEquiv.symm r).elim
    (fun t => lifted S t i j) (fun b => difference b.val i.val j.val)
end OptCorrEqEFG.QuadSimplex


