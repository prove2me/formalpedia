-- Prove2me | Definitions.hex_97.hex_71.Def_ZSZLPCodes_QAbelian
-- name    : ZSZLPCodes_QAbelian
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:28.997351+00:00
-- url     : https://prove2.me/theorems/977105cb-1679-54ab-ab92-96923f2ab9f2
-- title:
--   The abelian five-block code $Q(a,b,c,d)$, annihilators $\mathrm{Ann}(p)$ and $K(p,q)$
-- statement:
--   For a finite abelian group $G$ and $a,b,c,d\in R=\mathbb F_2[G]$, $Q(a,b,c,d)$ is the CSS code (1) with $A,B,C,D$ the regular representations of $a,b,c,d$ (Appendix D.1; for abelian $G$ the left and right representations coincide, and the Lean uses $L[\cdot]$). For $p,q\in R$ (eqs. (91)–(92)):
--   $$\mathrm{Ann}(p)=\{r\in R: rp=0\},\qquad K(p,q)=p\,\mathrm{Ann}(q)\cap q\,\mathrm{Ann}(p),$$
--   where $p\,\mathrm{Ann}(q)=\{pt: t\in\mathrm{Ann}(q)\}$.
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Appendix D.1, eqs. (91)–(92), (98), pp. 59–60

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_8b.hex_e1.Def_ZSZLPCodes_FiveBlock

namespace ZSZLPCodes

/-!
# The abelian five-block code `Q(a, b, c, d)`, annihilators and `K(p, q)`

arXiv:2607.27644v1, Appendix D.1, eqs. (91)–(92) and (98) (pp. 59–60).

For a finite abelian group `G` there is one regular representation (`L[p] = R[p]`), and
`Q(a, b, c, d)` is the CSS code (1) with `A, B, C, D` the regular representations of `a, b, c, d`.
-/

variable {G : Type*} [Group G]

/-- `H_X` of `Q(a, b, c, d)` (App. D.1): (1a) with `A, B, C, D` the regular representations of
`a, b, c, d` (for abelian `G`, `leftReg = rightReg`). -/
def abelianHX (a b c d : GA G) : Matrix (Fin 2 × G) (Fin 5 × G) (ZMod 2) :=
  fiveBlockHX (leftReg a) (leftReg b) (leftReg c) (leftReg d)

/-- `H_Z` of `Q(a, b, c, d)` (App. D.1): (1b) with `A, B, C, D` the regular representations of
`a, b, c, d`. -/
def abelianHZ (a b c d : GA G) : Matrix (Fin 2 × G) (Fin 5 × G) (ZMod 2) :=
  fiveBlockHZ (leftReg a) (leftReg b) (leftReg c) (leftReg d)

/-- The annihilator `Ann(p) = {r ∈ R : r p = 0}` (eq. (91)). -/
def Ann (p : GA G) : Set (GA G) := {r | r * p = 0}

/-- `K(p, q) = p·Ann(q) ∩ q·Ann(p)` (eq. (92)), as sets of products. -/
def K (p q : GA G) : Set (GA G) :=
  ((fun t => p * t) '' Ann q) ∩ ((fun t => q * t) '' Ann p)

end ZSZLPCodes


