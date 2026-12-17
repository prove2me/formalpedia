-- Prove2me | Definitions.hex_27.hex_e4.Def_OnlineSelfishLB_SpeedSizeFeasible
-- name    : OnlineSelfishLB_SpeedSizeFeasible
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:38:18.557958+00:00
-- url     : https://prove2.me/theorems/27e45b4a-0eae-5eb7-9c58-02a60368a374
-- title:
--   Speed-size-feasible fractional allocations (Definition 3)
-- statement:
--   A fractional allocation $x$ is **speed-size-feasible with constant $c$** for the optimum value $\mathrm{OPT}$ if for every machine $i$ and job $j$ with $x_{ij}>0$: (1) $p_j\le c\,s_i\,\mathrm{OPT}$ and (2) $s_i\ge s_1/(c\,m)$, where $s_1=\max_i s_i$.
--
--   **Formalization Note** "$c$ is a constant" is expressed by the quantifier order of each statement (Lemmas 9 and 16: one $c$ for all instances; Lemmas 8 and 15: any $c>0$, their constants depending on it). $\mathrm{OPT}$ is passed in: the makespan optimum in Section 4, the $\ell_q$ optimum in Section 5.
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Definition 3, p. 5

import Mathlib

namespace OnlineSelfishLB

/-!
# Speed-size-feasible fractional allocations (Definition 3)

Wang, Xu and Zhang, *Online Selfish Load Balancing*, arXiv:2412.20711v3, Definition 3, p. 5.

**Formalization Note.**
* The constant `c` of Definition 3 is an explicit parameter; "c is a constant" is expressed by
  the quantifier order of the statements that use it (Lemmas 9 and 16 assert one `c` for all
  instances; Lemmas 8 and 15 take any `c > 0` and let their constants depend on it).
* `opt` is the optimal objective `OPT` of the instance; the statements pass the makespan `OPT`
  (Section 4) or the ℓq `OPT` (Section 5).
* `s₁`, "the highest machine speed", is `⨆ i, s i` (the maximum over `Fin m`, `m ≥ 1`).
-/

/-- Definition 3 (speed-size-feasible, p. 5) with constant `c`: for every machine `i` and job `j`
with `x i j > 0`, (1) `p_j ≤ c · s_i · OPT` and (2) `s_i ≥ s₁ / (c · m)`, `s₁` the highest speed. -/
def SpeedSizeFeasible {m n : ℕ} (c : ℝ) (s : Fin m → ℝ) (p : Fin n → ℝ)
    (x : Fin m → Fin n → ℝ) (opt : ℝ) : Prop :=
  ∀ i j, 0 < x i j → p j ≤ c * s i * opt ∧ (⨆ i', s i') / (c * m) ≤ s i

end OnlineSelfishLB


