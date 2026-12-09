-- Prove2me | Definitions.hex_fc.hex_47.Def_Cycbp_Far
-- name    : Cycbp_Far
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:55:15.749718+00:00
-- url     : https://prove2.me/theorems/fc470d3c-8477-5f9d-a499-e02e47af1619
-- title:
--   An ordering of $\{0,\dots,N-1\}$: residues $0,1 \bmod 4$ upwards, then $2,3 \bmod 4$ downwards
-- statement:
--   This bundle defines a fixed reordering of an initial segment of the natural numbers used in the construction of short paths.
--
--   For $N,t\in\mathbb N$, `ordI N t` is the $t$-th element of the ordering
--   $$0,1,4,5,8,9,\dots\ \text{(the integers}\equiv0,1\ (\mathrm{mod}\ 4)\text{, upwards)},\ \text{then}\ \dots,7,6,3,2\ \text{(those}\equiv2,3\ (\mathrm{mod}\ 4)\text{, downwards)}.$$
--   Explicitly, with natural-number arithmetic,
--   $$\mathrm{ordI}(N,t)=\begin{cases}2t-(t \bmod 2), & t<\lfloor (N+1)/2\rfloor,\\ 2s+2-(s\bmod 2)\ \text{ with } s=N-1-t, & \text{otherwise.}\end{cases}$$
--   So the first half of the positions runs upward through $0,1,4,5,\dots$ and the second half runs downward through $\dots,6,3,2$, ending with value $2$ at $t=N-1$ (for $N\ge3$).
--
--   According to the module header, the ordering is the one of the lemma "an ordering", used for the lemma on short paths and the theorem on far pairs, which bounds the round by which a pair joined by a path on $m\ge k$ vertices becomes an edge by $\max\bigl((k+1)/2,\ r(m,k)\bigr)$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

/-! ## Lemma "difference 3" and Lemma "an ordering" -/

/-- The ordering of `0, …, N-1` of Lemma "an ordering": first the integers `≡ 0, 1 (mod 4)` upwards,
then those `≡ 2, 3 (mod 4)` downwards. -/
def ordI (N t : ℕ) : ℕ :=
  if t < (N + 1) / 2 then 2 * t - t % 2 else 2 * (N - 1 - t) + 2 - (N - 1 - t) % 2

/-! ## Lemma "short paths" -/

/-! ## Theorem "far pairs" -/

end Cycbp


