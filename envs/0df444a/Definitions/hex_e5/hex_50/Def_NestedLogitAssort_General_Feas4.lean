-- Prove2me | Definitions.hex_e5.hex_50.Def_NestedLogitAssort_General_Feas4
-- name    : NestedLogitAssort_General_Feas4
-- status  : Definition
-- author  : @mikedeng1
-- created : 2026-10-29T18:41:35.541358+00:00
-- url     : https://prove2.me/theorems/e550db4d-2f5c-4108-92aa-837ac2e134c0
-- title:
--   Feasibility in the restricted linear program (4)
-- statement:
--   Given, for every nest $i$, a collection $\mathcal C_i$ of candidate assortments (the paper's $\{A_{it}:t\in T_i\}$), the restricted linear program (4) is
--
--   $$
--   \min\ x\quad\text{s.t.}\quad v_0\,x\ge\sum_{i\in M}y_i,\qquad y_i\ge V_i(S_i)^{\gamma_i}\bigl(R_i(S_i)-x\bigr)\ \ \text{for all } S_i\in\mathcal C_i,\ i\in M .
--   $$
--
--   A pair $(x,y)$ is feasible for (4) when it satisfies both sets of constraints.
-- source:
--   Davis, Gallego & Topaloglu, Assortment Optimization under Variants of the Nested Logit Model, revised manuscript of June 18, 2013, eq. (4), p. 12

import Mathlib
import Definitions.hex_0b.hex_24.Def_NestedLogitAssort_General_T

namespace NestedLogitAssort.General

/-- **Feasibility in the restricted linear program (4).**
Davis, Gallego & Topaloglu, *Assortment Optimization under Variants of the Nested Logit Model*,
revised manuscript of June 18, 2013, eq. (4), p. 12:
`min x` s.t. `v_0 x ≥ ∑_{i ∈ M} y_i`, `y_i ≥ V_i(S_i)^{γ_i}(R_i(S_i) − x)` for all
`S_i ∈ {A_{it} : t ∈ T_i}`, `i ∈ M`.

The collection of candidate assortments `{A_{it} : t ∈ T_i}` of nest `i` is `C i`. -/
def Feas4 {M : Type*} [Fintype M] {n : ℕ} (I : Instance M n) (C : M → Set (Finset (Fin n)))
    (x : ℝ) (y : M → ℝ) : Prop :=
  ∑ i, y i ≤ I.v0 * x ∧ ∀ i, ∀ S ∈ C i, T I i S x ≤ y i

end NestedLogitAssort.General


