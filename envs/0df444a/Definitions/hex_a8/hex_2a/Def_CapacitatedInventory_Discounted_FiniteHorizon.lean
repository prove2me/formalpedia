-- Prove2me | Definitions.hex_a8.hex_2a.Def_CapacitatedInventory_Discounted_FiniteHorizon
-- name    : CapacitatedInventory_Discounted_FiniteHorizon
-- status  : Definition
-- author  : @naimengye
-- created : 2026-11-25T18:29:43.511998+00:00
-- url     : https://prove2.me/theorems/a82a648f-b6d4-4dfb-a9da-3c76ab04b55d
-- title:
--   Finite-horizon value functions $v_n$, $J_n$, $I_n$ and critical numbers $y_n^*$
-- statement:
--   The finite-horizon functional equations of Section 3. With capacity $b$ and the model data fixed, set $v_0 = J_0 = I_0 = 0$ and, for $n\ge 1$,
--   $$J_n(y) = cy + G(y) + \alpha\,\mathbb E\,v_{n-1}(y-D),\qquad I_n(x) = \min\{J_n(y) : y\in Y(x)\},\qquad v_n(x) = -cx + I_n(x),$$
--   where $Y(x)=[x,x+b]$ and the expectation is over the one-period demand $D$. The critical number $y_n^*$ is the smallest global minimizer of $J_n$.
--
--   The paper introduces $v_n(x)$ as the minimal expected discounted cost with $n$ periods remaining from inventory $x$, and notes that it satisfies these equations; here $v_n$ is defined by the equations, and its meaning as an optimal $n$-period cost is the separate statement "Section 3, remark after Theorem 2".
--
--   **Formalization Note** The expectation is a Bochner integral, the minimum is an infimum of the image of $[x,x+b]$, and the smallest minimizer is the infimum of the set of global minimizers. These coincide with the paper's quantities when $v_{n-1}(y-D)$ is integrable, $J_n$ attains its minimum on $[x,x+b]$ and the set of minimizers of $J_n$ has a least element; Theorem 2 asserts all three.
-- source:
--   Federgruen & Zipkin (1986), An Inventory Model with Limited Production Capacity and Uncertain Demands II. The Discounted-Cost Criterion, Math. Oper. Res. 11(2) 208-215, doi:10.1287/moor.11.2.208 (published version), Section 3, p. 210 (PDF p. 3): functional equations for v_n, J_n, I_n; Theorem 2(a) for y_n*

import Mathlib
import Definitions.hex_10.hex_11.Def_CapacitatedInventory_Discounted_Model

open MeasureTheory

namespace CapacitatedInventory.Discounted

/-- The set of global minimizers of `f : ℝ → ℝ`. -/
def minimizers (f : ℝ → ℝ) : Set ℝ := {y | ∀ z, f y ≤ f z}

/-- The smallest global minimizer of `f`, as the infimum of the set of minimizers. It is a
minimizer exactly when that set is nonempty, bounded below and closed; the theorems that use it
assert this (`IsLeast (minimizers f) (smallestMinimizer f)`). -/
noncomputable def smallestMinimizer (f : ℝ → ℝ) : ℝ := sInf (minimizers f)

/-- The finite-horizon value functions `v_n` of Section 3, by the functional equations:
`v_0 = 0` and, for `n ≥ 1`,
`v_n(x) = -c x + min {c y + G(y) + α E v_{n-1}(y - D) : y ∈ Y(x)}`. -/
noncomputable def value (M : Data) (b : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => -M.c * x +
      sInf ((fun y => M.c * y + M.G y + M.α * ∫ d, value M b n (y - d) ∂M.μ) '' feasibleSet b x)

/-- `J_n(y) = c y + G(y) + α E v_{n-1}(y - D)` for `n ≥ 1`, and `J_0 = 0`. -/
noncomputable def J (M : Data) (b : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, y => M.c * y + M.G y + M.α * ∫ d, value M b n (y - d) ∂M.μ

/-- `I_n(x) = min {J_n(y) : y ∈ Y(x)}` for `n ≥ 1`, and `I_0 = 0`. -/
noncomputable def I (M : Data) (b : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => sInf (J M b (n + 1) '' feasibleSet b x)

/-- `y_n*`: the smallest global minimizer of `J_n` (the critical number of period `n`). -/
noncomputable def yStar (M : Data) (b : ℝ) (n : ℕ) : ℝ := smallestMinimizer (J M b n)

/-- The functional equation `v_n(x) = -c x + I_n(x)`, `n ≥ 1`, holds by definition. -/
theorem value_succ (M : Data) (b : ℝ) (n : ℕ) (x : ℝ) :
    value M b (n + 1) x = -M.c * x + I M b (n + 1) x := rfl

end CapacitatedInventory.Discounted


