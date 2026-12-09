-- Prove2me | Definitions.hex_64.hex_f2.Def_FMS1_Even_Upper_NonBip_MidPath
-- name    : FMS1_Even_Upper_NonBip_MidPath
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:55:29.60136+00:00
-- url     : https://prove2.me/theorems/64f2e758-4d0d-5adc-9201-054ded3a8e09
-- title:
--   Index bookkeeping for an odd path built along a fold walk: arm positions and base-$(k-1)$ digit steps
-- statement:
--   This bundle provides the bookkeeping used to describe an odd path in $G_1$ along the two arms of a fold walk. In the fold-walk notation, $v_j=u(c-j)$ and $w_j=u(c+1+j)$. The path is given by two index sequences $A$ (indices of $v$'s) and $B$ (indices of $w$'s), written in base $b=k-1$ as $A_i=b\,D_i+R_i$.
--
--   1. **`MidPathAux.armPos n c A B i`**: the walk position of the $i$-th vertex of the path, which first visits $v_{A(n-1)},\dots,v_{A(0)}$ and then $w_{B(0)},w_{B(1)},\dots$:
--   $$\mathrm{armPos}(i)=\begin{cases}c-A(n-1-i), & i<n,\\ c+1+B(i-n), & i\ge n,\end{cases}$$
--   with natural-number subtraction.
--   2. **`MidPathAux.Step b D R D' R'`**: the admissible moves between consecutive digit pairs $(D,R)\to(D',R')$, representing values $bD+R$. They are: $+1$ ($D'=D$, $R'=R+1$); $-1$ ($D'=D$, $R=R'+1$); $+b$ ($D'=D+1$, $R'=R$); $+1$ with carry ($D'=D+1$, $R'=0$, $R+1=b$); and $-1$ with borrow ($D=D'+1$, $R=0$, $R'+1=b$).
--
--   The bundle also defines a tactic macro `midpath_tac` that discharges the resulting case conditions by linear arithmetic.
--
--   According to the module header, these serve the proof of Claim 6.9 (the odd path of $G_1$, including a repair of one step of the paper's argument) in the even-$k$ upper bound for non-bipartite graphs.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Definitions.hex_9f.hex_62.Def_FMS1_Even_Upper_NonBip_Fold

/-!
# Proof of `evn.midpath`: Claim 6.9, the odd path of `G_1` (with the repair of l.1005)

The path is described by two index sequences: `A` (indices `j` of `v_j = u (c - j)`, from `v_0` to `v_ℓ`)
and `B` (indices of `w_j = u (c + 1 + j)`, from `w_0` to `w_{ℓ'}`), each written in digits base `b = k - 1`
(`A i = b * DA i + RA i`), so that every case condition is linear arithmetic.
-/

namespace Cycbp

universe u

namespace MidPathAux

variable {V : Type u} {G : SimpleGraph V}

/-- Walk position of the `i`-th vertex: first `v_{A (n-1)}, …, v_{A 0}`, then `w_{B 0}, …`. -/
def armPos (n c : ℕ) (A B : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < n then c - A (n - 1 - i) else c + 1 + B (i - n)

/-- Admissible digit steps `(D, R) → (D', R')` (values `b D + R`): `+1`, `-1`, `+b`, `+1` with carry,
`-1` with borrow. -/
def Step (b D R D' R' : ℕ) : Prop :=
  (D' = D ∧ R' = R + 1) ∨ (D' = D ∧ R = R' + 1) ∨ (D' = D + 1 ∧ R' = R) ∨
  (D' = D + 1 ∧ R' = 0 ∧ R + 1 = b) ∨ (D = D' + 1 ∧ R = 0 ∧ R' + 1 = b)

end MidPathAux

end Cycbp


