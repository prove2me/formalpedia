-- Prove2me | Definitions.hex_00.hex_25.Def_ChoresWMMS_Theorem5Instance
-- name    : ChoresWMMS_Theorem5Instance
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T09:34:47.653072+00:00
-- url     : https://prove2.me/theorems/0025e5c8-13af-5992-93cc-36dcfe5cac27
-- title:
--   The Theorem 5 instance (Table 7)
-- statement:
--   The hard instance of Theorem 5 (Appendix C.2, Table 7), for $n\ge2$ agents.
--
--   Let
--
--   $$
--   \alpha=\frac{n+\sqrt{5n^2-4n}}{2n}.
--   $$
--
--   There are $2n-1$ items, split into $M_1=\{e_1\}$, $M_2=\{e_2,\dots,e_n\}$ and $M_3=\{e_{n+1},\dots,e_{2n-1}\}$. The items within each set are identical. Weights and costs are:
--
--   | agent | weight | $e\in M_1$ | $e\in M_2$ | $e\in M_3$ |
--   |---|---|---|---|---|
--   | $a_1$ | $1/\alpha$ | $1/\alpha$ | $1/(n\alpha^2)$ | $0$ |
--   | $a_i$, $i\ge2$ | $1/(n\alpha^2)$ | $1/(n\alpha)$ | $1/(n\alpha)$ | $1/(n\alpha^2)$ |
--
--   **Formalization Note.** Agents are `Fin n`, with $a_1$ the index $0$. Items are `Fin (n + (n - 1))`: index $0$ is $e_1$, indices $1,\dots,n-1$ form $M_2$, and indices $n,\dots,2n-2$ form $M_3$. The number $\alpha$ is `t5α n`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix C.2, p. 34, Table 7

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

/-!
# The instance of Theorem 5 (arXiv:2510.06581v2, Appendix C.2, Table 7)

For `n ≥ 2` agents and `2n − 1` items: item `0` is `M_1 = {e_1}`, items `1, …, n−1` form
`M_2 = {e_2, …, e_n}` and items `n, …, 2n−2` form `M_3 = {e_{n+1}, …, e_{2n−1}}`. With
`α = (n + √(5n² − 4n))/(2n)`, agent `a_1` (index `0`) has weight `1/α` and costs `1/α`, `1/(nα²)`,
`0` on `M_1, M_2, M_3`; every other agent has weight `1/(nα²)` and costs `1/(nα)`, `1/(nα)`,
`1/(nα²)`.
-/

noncomputable section

namespace ChoresWMMS

/-- The number `α = (n + √(5n² − 4n))/(2n)` of Theorem 5. -/
def t5α (n : ℕ) : ℝ := (n + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n)

/-- Costs of the Theorem 5 instance by (agent index, item index). -/
def t5v (n : ℕ) (α : ℝ) (a i : ℕ) : ℝ :=
  if a = 0 then (if i = 0 then 1 / α else if i < n then 1 / (n * α ^ 2) else 0)
  else (if i < n then 1 / (n * α) else 1 / (n * α ^ 2))

/-- Weights of the Theorem 5 instance by agent index. -/
def t5w (n : ℕ) (α : ℝ) (a : ℕ) : ℝ := if a = 0 then 1 / α else 1 / (n * α ^ 2)

/-- The instance of Table 7 with `n` agents and `2n − 1` items. -/
def t5I (n : ℕ) : Instance (Fin n) (Fin (n + (n - 1))) :=
  ⟨fun a => t5w n (t5α n) a.val, fun a e => t5v n (t5α n) a.val e.val⟩

end ChoresWMMS


