-- Prove2me | Definitions.hex_cf.hex_70.Def_NSWUGHard_GapReduction
-- name    : NSWUGHard_GapReduction
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:33.767821+00:00
-- url     : https://prove2.me/theorems/cf708932-7829-5c10-8b80-7b7b33715e7a
-- title:
--   The GAP instance of Theorem 1.3
-- statement:
--   The reduction instance of Theorem 4.1 with every large good valued $c/(|A|3^R)$, $c=32/27$, by the agents who value it positively; every large good has size $1$, every other good a positive size small enough that any bundle containing no large good has size at most $1$, and every agent has capacity $1$. The size condition is a predicate on the size function (the paper does not fix the small sizes).
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, proof of Theorem 1.3, p. 21 (PDF 21)

import Mathlib
import Definitions.hex_ae.hex_83.Def_NSWUGHard_Reduction

noncomputable section
open Classical

namespace NSWUGHard

namespace UGInstance

variable (L : UGInstance)

/-- The large-good value `c/(|A|·3^R)`, `c = 32/27`, of the GAP instance (arXiv:2605.27098v2,
proof of Theorem 1.3, p. 21). -/
def gapLargeValue : ℝ := (32 / 27) / ((L.nA : ℝ) * 3 ^ L.R)

/-- Valuations of the GAP instance (p. 21): the reduction instance of Theorem 4.1 with every large
good valued at `c/(|A|3^R)` by the agents who value it positively. -/
def gapVal (ε δ : ℝ) : L.RAgent → L.RGood δ → ℝ := L.redVal ε δ L.gapLargeValue

/-- Sizes of the GAP instance (p. 21): every large good has size `1`; every other good has a
positive size, small enough that every bundle containing no large good has size at most `1`.
(Agent capacities are all `1`.) -/
def GapSizeSpec {δ : ℝ} (s : L.RGood δ → ℝ) : Prop :=
  (∀ g : L.LargeGood, s (Sum.inr (Sum.inl g)) = 1) ∧
  (∀ g : L.RGood δ, (∀ g' : L.LargeGood, g ≠ Sum.inr (Sum.inl g')) → 0 < s g) ∧
  (∀ S : Finset (L.RGood δ), (∀ g' : L.LargeGood, Sum.inr (Sum.inl g') ∉ S) → ∑ g ∈ S, s g ≤ 1)

end UGInstance

end NSWUGHard


