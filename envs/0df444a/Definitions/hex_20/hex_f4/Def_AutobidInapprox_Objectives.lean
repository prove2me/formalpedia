-- Prove2me | Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
-- name    : AutobidInapprox_Objectives
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:35.535622+00:00
-- url     : https://prove2.me/theorems/20f4d295-17ce-59cc-ac39-b3a7f1f3cb27
-- title:
--   Welfare, revenue and the optimal allocation
-- statement:
--   For an allocation $x$: welfare $W(x)=\sum_{i,j}x_{ij}v_{ij}$ (liquid welfare with $B_i=\infty$, $\tau_i=1$), revenue $\mathrm{Rev}(m,x)=\sum_{i,j}x_{ij}p_{ij}$ (equal to $\sum_jp_j$ under Definition 2.1). An allocation unfettered by equilibrium constraints is $x\in[0,1]^{N\times S}$ with $\sum_ix_{ij}=1$ for every item; the welfare of the optimal allocation is $\sup_x W(x)$ over such $x$ (the supremum of an empty set, which occurs only with items and no autobidders, is $0$).
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Section 2, pp. 7, 9-10 (PDF 9, 11-12)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

noncomputable section
open Classical

namespace AutobidInapprox

/-- A (fractional) allocation unfettered by equilibrium constraints: `x_{ij} ∈ [0, 1]` and every
item is fully allocated. -/
def IsAllocation {N S : Type} [Fintype N] (x : N → S → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ ∀ j, ∑ i, x i j = 1

namespace Instance

variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)

/-- **Welfare** of an allocation (arXiv:2602.09110v1, Section 2, p. 7): with budgets `B_i = +∞` and
RoS targets `τ_i = 1` the liquid welfare `LWel(x) = Σ_i min{B_i, (1/τ_i) Σ_j x_{ij} v_{ij}}` is the
ordinary welfare `Σ_i Σ_j x_{ij} v_{ij}`. -/
def welfare (x : N → S → ℝ) : ℝ := ∑ i, ∑ j, x i j * I.val i j

/-- **Revenue** (Section 2, p. 7): the total payment `Σ_i Σ_j x_{ij} p_{ij}`. Under Definition 2.1
every item is fully allocated and all its winners pay the same price `p_j`, so this is `Σ_j p_j`. -/
def revenue (m : N → ℝ) (x : N → S → ℝ) : ℝ := ∑ i, ∑ j, x i j * I.price m i j

/-- The welfare of the optimal allocation, `sup_{x*} LWel(x*)` (pp. 7, 10; Corollary 3.15): the
supremum of the welfare over all allocations. The set is bounded above by `Σ_{i,j} v_{ij}`; it is
empty only when there are items but no autobidders, and then the value is `0`. -/
def optAllocWelfare : ℝ := sSup {w | ∃ x, IsAllocation x ∧ w = I.welfare x}

end Instance

end AutobidInapprox


