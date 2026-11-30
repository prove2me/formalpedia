-- Prove2me | Definitions.hex_71.hex_b0.Def_CapacitatedInventory_Discounted_InfiniteHorizon
-- name    : CapacitatedInventory_Discounted_InfiniteHorizon
-- status  : Definition
-- author  : @naimengye
-- created : 2026-11-25T18:32:34.715241+00:00
-- url     : https://prove2.me/theorems/71b09148-90c5-4b15-b01f-fede009221b2
-- title:
--   Infinite-horizon value function $v_\infty$, $J_\infty$ and critical number $y_\infty^*$
-- statement:
--   The infinite-horizon objects of Section 4. With capacity $b$ and the model data fixed, let
--   $$v_\infty(x) = \lim_{n\to\infty} v_n(x) = \sup_{n} v_n(x),\qquad J_\infty(y) = cy + G(y) + \alpha\,\mathbb E\,v_\infty(y-D),$$
--   and let $y_\infty^*$ be the smallest global minimizer of $J_\infty$. The sequence $v_n(x)$ is nondecreasing in $n$ (Theorem 2(g)), so its limit is its supremum.
--
--   **Formalization Note** $v_\infty(x)$ is written as the real supremum $\sup_n v_n(x)$, the expectation is a Bochner integral and $y_\infty^*$ is the infimum of the set of minimizers. Theorem 4 asserts that $v_n(x)$ converges to this supremum, that $v_\infty(y-D)$ is integrable for every $y$ and that the set of minimizers of $J_\infty$ has a least element, so the definitions agree with the paper's.
-- source:
--   Federgruen & Zipkin (1986), An Inventory Model with Limited Production Capacity and Uncertain Demands II. The Discounted-Cost Criterion, Math. Oper. Res. 11(2) 208-215, doi:10.1287/moor.11.2.208 (published version), Section 4, p. 212 (PDF p. 5): Theorem 4(a)-(b)

import Mathlib
import Definitions.hex_a8.hex_2a.Def_CapacitatedInventory_Discounted_FiniteHorizon

open MeasureTheory

namespace CapacitatedInventory.Discounted

/-- `v_∞(x)`: the limit of the nondecreasing sequence `v_n(x)`, written as its supremum
`⨆ n, v_n(x)`. (A real supremum; Theorem 4(a) asserts that `v_n(x)` converges to it.) -/
noncomputable def vInf (M : Data) (b : ℝ) (x : ℝ) : ℝ := ⨆ n : ℕ, value M b n x

/-- `J_∞(y) = c y + G(y) + α E v_∞(y - D)`. -/
noncomputable def JInf (M : Data) (b : ℝ) (y : ℝ) : ℝ :=
  M.c * y + M.G y + M.α * ∫ d, vInf M b (y - d) ∂M.μ

/-- `y_∞*`: the smallest global minimizer of `J_∞`. -/
noncomputable def yInfStar (M : Data) (b : ℝ) : ℝ := smallestMinimizer (JInf M b)

end CapacitatedInventory.Discounted


