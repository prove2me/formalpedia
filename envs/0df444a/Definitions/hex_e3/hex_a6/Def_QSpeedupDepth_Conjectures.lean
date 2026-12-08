-- Prove2me | Definitions.hex_e3.hex_a6.Def_QSpeedupDepth_Conjectures
-- name    : QSpeedupDepth_Conjectures
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:31.639826+00:00
-- url     : https://prove2.me/theorems/e3a6954f-947e-5e45-8cd1-826b8310bceb
-- title:
--   Conjecture 1, Conjecture 2, the simulation conjecture and the Aaronson-Ambainis conjecture (as propositions)
-- statement:
--   **Conjecture 1**: there are absolute $c,C>0$ such that every $t$-query algorithm ($t\ge1$) has a variable with $\mathbb E_x[W_i(x)]\ge c(\delta/t)^C$, $\delta=\min\{\Pr[f\ge2/3],\Pr[f\le1/3]\}$. **Conjecture 2**: the same with $\mathbb E_x[W_i(x)]\ge c\,(t(1+\ln(1/\delta)))^{-C}$ when $\delta>0$. **Simulation conjecture**: there is an absolute $C$ such that every $t$-query algorithm, for all $\varepsilon,\delta>0$, has a decision tree with real leaves of depth $\le C(1+t+1/\varepsilon+1/\delta)^C$ within $\varepsilon$ of $f$ on a $1-\delta$ fraction of inputs. **Aaronson–Ambainis**: there are absolute $c,C>0$ such that every polynomial $p:\{0,1\}^N\to[0,1]$ of degree $\le t$ ($N,t\ge1$) has a variable with $\mathrm{Inf}_i(p)\ge c(\mathrm{Var}(p)/t)^C$.
--
--   **Formalization Note** $\mathrm{poly}(x)$ as a lower bound is $c\,x^C$ with absolute constants; as an upper bound $C(1+\cdots)^C$. In Conjecture 2, $\ln(1/\delta)$ is written $1+\ln(1/\delta)$: $\delta\le1/2$ always, so the forms agree up to the constants, and $\delta>0$ is assumed (the conjectured bound is $0$ at $\delta=0$). A $t$-query algorithm is `ParallelQueryAlg N 1 t`. These are hypotheses only; the platform's Aaronson–Ambainis statement is not used.
-- source:
--   arXiv:2608.19158v1, p. 1, Conjecture 1 p. 3, Conjecture 2 p. 37

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances
import Definitions.hex_4c.hex_f3.Def_QSpeedupDepth_Restrictions

set_option autoImplicit false

namespace QSpeedupDepth

/-! The four conjectures of the paper, as propositions (hypotheses only; arXiv:2608.19158v1,
p. 1 (simulation conjecture, Aaronson–Ambainis conjecture), Conjecture 1 p. 3, Conjecture 2 p. 37).
`O(·)`, `Ω(·)`, `poly(·)` are absolute constants quantified outermost. A `t`-query algorithm is a
`1`-parallel `t`-round algorithm (`ParallelQueryAlg N 1 t`). -/

/-- **Conjecture 1** (p. 3): every `t`-query algorithm has a variable `i` with
`E_x[W_i(x)] ≥ poly(δ/t)`, `δ = min{Pr[f ≥ 2/3], Pr[f ≤ 1/3]}`; `poly(δ/t)` as a lower bound is
`c·(δ/t)^C` with absolute `c, C > 0`. -/
def Conjecture1 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N t : ℕ), 1 ≤ t → ∀ A : ParallelQueryAlg N 1 t,
    ∃ i : Fin N, c * (A.deltaAR / t) ^ C ≤ A.EW i

/-- **Conjecture 2** (strong version of Conjecture 1, p. 37): `E_x[W_i(x)] ≥ poly(1/(t log(1/δ)))`,
read as `c·(t·(1 + ln(1/δ)))^{−C}` (`δ ≤ 1/2` always, so `1 + ln(1/δ)` and `ln(1/δ)` agree up to the
absolute constants), for `δ > 0` (at `δ = 0` the conjectured bound is `0`). -/
def Conjecture2 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N t : ℕ), 1 ≤ t → ∀ A : ParallelQueryAlg N 1 t,
    0 < A.deltaAR → ∃ i : Fin N, c * ((t : ℝ) * (1 + Real.log (1 / A.deltaAR))) ^ (-C) ≤ A.EW i

/-- **The simulation conjecture** (p. 1): for every `t`-query algorithm and `ε, δ > 0` there is a
classical algorithm making `poly(t, 1/ε, 1/δ)` queries that approximates the acceptance probability
within `ε` on a `1 − δ` fraction of inputs; the classical algorithm is a decision tree with real leaf
labels of depth `≤ C·(1 + t + 1/ε + 1/δ)^C`, `C` absolute. -/
def SimulationConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N t : ℕ) (A : ParallelQueryAlg N 1 t) (ε δ : ℝ), 0 < ε → 0 < δ →
    ∃ T : QMAvsQCMAH.DTree (Fin N) ℝ, (T.depth : ℝ) ≤ C * (1 + t + 1 / ε + 1 / δ) ^ C ∧
      1 - δ ≤ prX (fun x => |T.eval x - A.acc x| ≤ ε)

/-- `p : {0,1}^N → ℝ` is a polynomial of degree at most `t`: `p(x) = Σ_{|S| ≤ t} a_S ∏_{i∈S} x_i`. -/
def HasDegreeLE {N : ℕ} (p : Cube N → ℝ) (t : ℕ) : Prop :=
  ∃ a : Finset (Fin N) → ℝ, (∀ S, t < S.card → a S = 0) ∧
    ∀ x, p x = ∑ S, a S * ∏ i ∈ S, (if x i then (1 : ℝ) else 0)

/-- **The Aaronson–Ambainis conjecture** (p. 1): every bounded degree-`t` polynomial
`p : {0,1}^N → [0,1]` has a variable with `Inf_i(p) ≥ poly(Var(p)/t)`, read as `c·(Var(p)/t)^C`
with absolute `c, C > 0` (`Inf_i(p) = E[(p(x) − p(x^{⊕i}))²]`, the paper's normalization, p. 48);
for `N ≥ 1`, `t ≥ 1`. -/
def AAConjecture : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (N t : ℕ), 1 ≤ N → 1 ≤ t → ∀ p : Cube N → ℝ, HasDegreeLE p t →
    (∀ x, 0 ≤ p x ∧ p x ≤ 1) → ∃ i : Fin N, c * (Var p / t) ^ C ≤ Inf p i

end QSpeedupDepth


