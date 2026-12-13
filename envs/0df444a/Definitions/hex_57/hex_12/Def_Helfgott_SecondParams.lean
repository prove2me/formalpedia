-- Prove2me | Definitions.hex_57.hex_12.Def_Helfgott_SecondParams
-- name    : Helfgott_SecondParams
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T14:12:38.937517+00:00
-- url     : https://prove2.me/theorems/5712c464-55cb-5dae-8042-0d2136bb2d91
-- title:
--   Second choice of parameters $U_2=\lfloor 1225T\rfloor$, $V_2=\lfloor T/3\rfloor$, $Q_2=T^2/349$ and the re-approximation predicate $\mathrm{Approx2}$
-- statement:
--   Second choice of parameters for the minor-arc analysis of the eta^2 sum, with $T=x^{1/3}\ge 6\cdot 10^6$: $U_2(T)=\lfloor 1225T\rfloor$, $V_2(T)=\lfloor T/3\rfloor$ and the re-approximation parameter $Q_2(T)=T^2/349$. Also the predicate $\mathrm{Approx2}(\alpha,x,\delta,a,q,Q_0)$: $2\alpha = a/q + \delta/x$ modulo $1$ with $(a,q)=1$, $|\delta/x|\le 1/(qQ_0)$ and $q\le Q_0$.
-- source:
--   Helfgott arXiv:1501.05438, Sec. 6.3.2 and (6.65); calr3/ternary-goldbach MinorArcs/SecondParams.lean and MinorArcs/TypeI.lean (def Approx2)

import Mathlib

namespace TernaryGoldbach.MinorArcs

/-- `U = ⌊1225 T⌋` (second choice of parameters, [H, (6.65)]). -/
noncomputable def U2 (T : ℝ) : ℕ := ⌊1225 * T⌋₊

/-- `V = ⌊T/3⌋` (second choice of parameters, [H, (6.65)]). -/
noncomputable def V2 (T : ℝ) : ℕ := ⌊T / 3⌋₊

/-- `Q₀ = T²/349` (re-approximation parameter of the second choice). -/
noncomputable def Q2 (T : ℝ) : ℝ := T ^ 2 / 349

/-- `2α = a/q + δ/x (mod 1)`, `(a,q) = 1`, `|δ/x| ≤ 1/(qQ₀)`, `q ≤ Q₀` [H, Lemmas 4.2.2-4.2.4]. -/
def Approx2 (α x δ : ℝ) (a : ℤ) (q : ℕ) (Q₀ : ℝ) : Prop :=
  1 ≤ q ∧ IsCoprime a (q : ℤ) ∧ (∃ k : ℤ, 2 * α = a / q + δ / x + k) ∧
    |δ / x| ≤ 1 / (q * Q₀) ∧ (q : ℝ) ≤ Q₀

end TernaryGoldbach.MinorArcs


