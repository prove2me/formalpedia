-- Prove2me | Definitions.hex_2f.hex_d4.Def_NSWUGHard_Allocation
-- name    : NSWUGHard_Allocation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:52.578689+00:00
-- url     : https://prove2.me/theorems/2fd4f314-24f3-559a-95d1-86a26fe59f8c
-- title:
--   Allocations of indivisible goods and additive bundle values
-- statement:
--   An allocation of a finite set of goods $G$ to a finite set of agents $N$ is an $|N|$-subpartition $X=(X_i)_{i\in N}$ of $G$: the bundles are pairwise disjoint and goods may stay unallocated. It is represented as a map $X:G\to N\cup\{\bot\}$ sending each good to the agent receiving it, or to $\bot$ if it is unallocated; $X_i=\{g: X(g)=i\}$. Valuations are additive: for single-good values $v_i(g)$, agent $i$'s utility is $v_i(X_i)=\sum_{g\in X_i}v_i(g)$.
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Section 2.2, p. 7 (PDF 7)

import Mathlib

noncomputable section
open Classical

namespace NSWUGHard

/-- **Allocations of indivisible goods** (Viswanathan, arXiv:2605.27098v2, Section 2.2, p. 7).
An allocation of the goods `G` to the agents `N` is an `|N|`-subpartition of `G`: every good is
given to at most one agent (`X g = some i`) or left unallocated (`X g = none`). The bundle of
agent `i` is `X_i = {g | X g = some i}`; bundles are pairwise disjoint by construction. -/
abbrev Allocation (N G : Type*) : Type _ := G → Option N

/-- **Additive bundle value** (Section 2.2, p. 7: "we assume agent valuations are additive;
that is, `v_i(S) = Σ_{g∈S} v_i({g})`"). `v i g` is agent `i`'s value for the single good `g`, and
`bundleValue v X i = v_i(X_i) = Σ_{g ∈ X_i} v i g` is the utility of agent `i` under `X`. -/
def bundleValue {N G : Type*} [Fintype G] (v : N → G → ℝ) (X : Allocation N G) (i : N) : ℝ :=
  ∑ g, if X g = some i then v i g else 0

end NSWUGHard


