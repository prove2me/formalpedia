-- Prove2me | Definitions.hex_61.hex_ba.Def_LogUtilityMarketMaker_IntervalMarket
-- name    : LogUtilityMarketMaker_IntervalMarket
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:17.262884+00:00
-- url     : https://prove2.me/theorems/61bad6c3-bed6-5766-8d25-054a79f12395
-- title:
--   Interval securities, the one-share purchase, the CLUM interval price and the set of queried indices of a decision tree
-- statement:
--   Outcomes are $\{0,1,\dots,N-1\}$ in a fixed order. An interval security $I_J$ corresponds to a nonempty set $J=\{l,l+1,\dots,r\}$ of consecutive indices, $0\le l\le r\le N-1$. Buying one share of $I_J$ transforms the integral state $q$ into $q'$ with $q'_i=q_i+1$ for $i\in J$ and $q'_i=q_i$ otherwise; its price under the CLUM with initial cost $C_0$ is $C(q')-C(q)$.
--
--   A deterministic adaptive algorithm with query access to the entries of $q$ is a decision tree (the published `QAlgorithms.DecisionTree (Fin N) ℕ ℝ`): an internal node queries an index $j$ and branches on the value $q_j$, a leaf outputs a real number. `queriedSet t q` is the set of distinct indices queried on the path that $q$ follows in $t$.
-- source:
--   Papireddygari, Wang, Waggoner and Pennock, Efficiency of Constant Log Utility Market Makers, arXiv:2510.12952v1, §4.1–4.2 (PDF pp. 6–7)

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_7b.hex_48.Def_LogUtilityMarketMaker_CLUM

namespace LogUtilityMarketMaker

open Finset

/-! # Interval securities and query algorithms (Section 4)

arXiv:2510.12952v1, §4.1–4.2 (PDF pp. 6–7). Outcomes are `{0, …, N − 1}` in a fixed order; an
interval security `I_J` corresponds to a nonempty set `J` of consecutive indices. Buying one share
of `I_J` adds `1` to `q_i` for `i ∈ J`, and costs `C(q′) − C(q)` under the CLUM with initial cost
`C₀`.

A deterministic adaptive algorithm with query access to the entries of `q` is the published
decision tree `QAlgorithms.DecisionTree (Fin N) ℕ ℝ`: a node queries an index `j` and branches on
the value `q_j`; a leaf outputs a price. -/

/-- A nonempty interval `J = {l, l+1, …, r}` of outcome indices, `0 ≤ l ≤ r ≤ N − 1`. -/
structure Interval (N : ℕ) where
  l : Fin N
  r : Fin N
  le : l ≤ r

/-- The state after one share of `I_J` is bought: `q′_i = q_i + 1` for `i ∈ J`, `q′_i = q_i`
otherwise. -/
def buyOneShare {N : ℕ} (q : Fin N → ℕ) (J : Interval N) : Fin N → ℕ :=
  fun i => if J.l ≤ i ∧ i ≤ J.r then q i + 1 else q i

/-- The CLUM price of one share of the interval security `I_J` at state `q`: `C(q′) − C(q)`. -/
noncomputable def intervalPrice {N : ℕ} (C0 : ℝ) (q : Fin N → ℕ) (J : Interval N) : ℝ :=
  cost C0 (fun i => (buyOneShare q J i : ℝ)) - cost C0 (fun i => (q i : ℝ))

/-- The set of distinct indices queried by a decision tree on input `x` (the queries on the path
that `x` follows; a repeated query is counted once). -/
def queriedSet {ι κ α : Type*} [DecidableEq ι] :
    QAlgorithms.DecisionTree ι κ α → (ι → κ) → Finset ι
  | .leaf _, _ => ∅
  | .node i next, x => insert i (queriedSet (next (x i)) x)

end LogUtilityMarketMaker


