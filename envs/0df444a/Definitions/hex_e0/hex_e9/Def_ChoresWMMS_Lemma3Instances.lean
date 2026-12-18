-- Prove2me | Definitions.hex_e0.hex_e9.Def_ChoresWMMS_Lemma3Instances
-- name    : ChoresWMMS_Lemma3Instances
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T09:46:14.000385+00:00
-- url     : https://prove2.me/theorems/e0e9489c-b399-5e24-8ae7-5230126c874e
-- title:
--   The hard instances $I_1$, $I_2$ of Lemma 3 (Tables 2 and 3)
-- statement:
--   The two hard two-agent instances in the proof of Lemma 3 (Section 6, Tables 2 and 3).
--
--   There are two agents $a_1,a_2$ with weights $w_1=\alpha t$ and $w_2=t$, so that $\alpha=w_1/w_2$, and three items $e_1,e_2,e_3$.
--
--   **Instance $I_1$** (Table 2), used for $1\le\alpha\le\sqrt2+1$:
--
--   | agent | $e_1$ | $e_2$ | $e_3$ |
--   |---|---|---|---|
--   | $a_1$ | $w_1$ | $w_2/2$ | $w_2/2$ |
--   | $a_2$ | $(w_1+w_2)/2$ | $w_2$ | $(w_1-w_2)/2$ |
--
--   **Instance $I_2$** (Table 3), used for $\alpha>\sqrt2+1$:
--
--   | agent | $e_1$ | $e_2$ | $e_3$ |
--   |---|---|---|---|
--   | $a_1$ | $w_1$ | $0$ | $w_2$ |
--   | $a_2$ | $w_1/2$ | $w_2$ | $w_1/2$ |
--
--   **Formalization Note.** Agents and items are indexed from $0$, and the weights are parametrized as $(\alpha t,t)$.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 6, p. 19, Tables 2 and 3

import Definitions.hex_68.hex_23.Def_ChoresWMMS_TwoAgent

/-!
# The two hard instances of Lemma 3 (arXiv:2510.06581v2, Section 6, Tables 2 and 3)

Two agents `a_1` (index `0`) and `a_2` (index `1`), three items `e_1, e_2, e_3` (indices `0,1,2`),
weights `w_1 = α t`, `w_2 = t` (so `α = w_1/w_2`).

* `I_1` (Table 2): `a_1` pays `w_1, w_2/2, w_2/2`; `a_2` pays `(w_1+w_2)/2, w_2, (w_1−w_2)/2`.
* `I_2` (Table 3): `a_1` pays `w_1, 0, w_2`; `a_2` pays `w_1/2, w_2, w_1/2`.
-/

noncomputable section

namespace ChoresWMMS

/-- Instance `I_1` of Lemma 3 (Table 2), with `w_1 = α t` and `w_2 = t`. -/
def lemma3I1 (α t : ℝ) : Instance (Fin 2) (Fin 3) :=
  ⟨![α * t, t], ![![α * t, t / 2, t / 2], ![(α + 1) * t / 2, t, (α - 1) * t / 2]]⟩

/-- Instance `I_2` of Lemma 3 (Table 3), with `w_1 = α t` and `w_2 = t`. -/
def lemma3I2 (α t : ℝ) : Instance (Fin 2) (Fin 3) :=
  ⟨![α * t, t], ![![α * t, 0, t], ![α * t / 2, t, α * t / 2]]⟩

end ChoresWMMS


