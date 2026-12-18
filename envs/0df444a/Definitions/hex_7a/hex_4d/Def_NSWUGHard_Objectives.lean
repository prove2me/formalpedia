-- Prove2me | Definitions.hex_7a.hex_4d.Def_NSWUGHard_Objectives
-- name    : NSWUGHard_Objectives
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:54.059971+00:00
-- url     : https://prove2.me/theorems/7a4d88e2-bc05-5229-8188-3467849a921e
-- title:
--   Nash social welfare, budgeted welfare, utilitarian welfare and GAP feasibility
-- statement:
--   For an allocation $X$ of an additive instance with $n=|N|$ agents:
--   - Nash social welfare $\mathrm{NSW}(X)=\big(\prod_{i\in N}v_i(X_i)\big)^{1/n}$ (real $n$-th root; it is $0$ when some agent has utility $0$);
--   - budgeted social welfare $\mathrm{USW}_b(X)=\sum_{i\in N}\min\{v_i(X_i),b_i\}$ for budgets $b_i$;
--   - utilitarian social welfare $\mathrm{USW}(X)=\sum_{i\in N}v_i(X_i)$;
--   - for good sizes $s_g$ and agent capacities $c_i$, $X$ is GAP-feasible if $\sum_{g\in X_i}s_g\le c_i$ for every agent $i$. Max GAP maximizes $\mathrm{USW}$ over feasible allocations.
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Section 2.3, p. 7 (PDF 7)

import Mathlib
import Definitions.hex_2f.hex_d4.Def_NSWUGHard_Allocation

noncomputable section
open Classical

namespace NSWUGHard

/-- **Nash social welfare** (arXiv:2605.27098v2, Section 2.3, p. 7):
`NSW(X) = (Π_{i∈N} v_i(X_i))^{1/n}` with `n = |N|`, the real `n`-th root (`Real.rpow`), which is
`0` when some agent has utility `0`. -/
def nashWelfare {N G : Type*} [Fintype N] [Fintype G] (v : N → G → ℝ) (X : Allocation N G) : ℝ :=
  (∏ i, bundleValue v X i) ^ ((1 : ℝ) / (Fintype.card N : ℝ))

/-- **Budgeted social welfare** (Section 2.3, p. 7): for agent budgets `b`,
`USW_b(X) = Σ_{i∈N} min{v_i(X_i), b_i}`. -/
def budgetedWelfare {N G : Type*} [Fintype N] [Fintype G] (v : N → G → ℝ) (b : N → ℝ)
    (X : Allocation N G) : ℝ :=
  ∑ i, min (bundleValue v X i) (b i)

/-- **Utilitarian social welfare** (Section 2.3, p. 7): `USW(X) = Σ_{i∈N} v_i(X_i)`. -/
def utilitarianWelfare {N G : Type*} [Fintype N] [Fintype G] (v : N → G → ℝ)
    (X : Allocation N G) : ℝ :=
  ∑ i, bundleValue v X i

/-- **GAP feasibility** (Section 2.3, p. 7): with good sizes `s_g` and agent capacities `c_i`,
an allocation is feasible if `Σ_{g∈X_i} s_g ≤ c_i` for every agent `i`. Max GAP maximizes
`utilitarianWelfare` over feasible allocations. -/
def GapFeasible {N G : Type*} [Fintype G] (s : G → ℝ) (c : N → ℝ) (X : Allocation N G) : Prop :=
  ∀ i, (∑ g, if X g = some i then s g else 0) ≤ c i

end NSWUGHard


