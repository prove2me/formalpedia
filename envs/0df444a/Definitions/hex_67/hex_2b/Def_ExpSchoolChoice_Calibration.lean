-- Prove2me | Definitions.hex_67.hex_2b.Def_ExpSchoolChoice_Calibration
-- name    : ExpSchoolChoice_Calibration
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:17:58.303255+00:00
-- url     : https://prove2.me/theorems/672be0d8-986a-5eb5-aa7f-4f2a4f546f5b
-- title:
--   Expected truth-telling rate and mixing probability of the recombinant markets
-- statement:
--   In an $N$-student synthetic market one fixed student is donor-sourced (truth rate $p_d$); each other student draws a donor list with probability $x$ (truth rate $p_d$) and reports truthfully with probability $1-x$ (Appendix C.3, p. 55).
--
--   1. **Expected truth rate** $\tau(x)=\frac1N p_d+\frac{N-1}{N}\big((1-x)\cdot1+x\cdot p_d\big)$.
--   2. **Closed-form mixing probability** $x(\tau)=\dfrac{p_d+(N-1)-N\tau}{(N-1)(1-p_d)}$.
--
--   **Formalization Note** $N\in\mathbb N$, $p_d,x,\tau\in\mathbb R$. Lean's $a/0=0$ only matters for $N\le1$ or $p_d=1$, which every theorem excludes.
-- source:
--   Freer, Klein and Ortega, Experimental School Choice with Parents, arXiv:2603.24615v1, Appendix C.3, p. 55

import Mathlib

namespace ExpSchoolChoice

/-!
# Truth-telling calibration of the recombinant markets (Appendix C.3)

Freer, Klein and Ortega, *Experimental School Choice with Parents*, arXiv:2603.24615v1,
Appendix C.3, p. 55 (PDF 56). In an `N`-student synthetic market one fixed student is
donor-sourced (truth rate `p_d`); each of the other `N − 1` students draws a donor list with
probability `x` (truth rate `p_d`) and reports truthfully with probability `1 − x`.

**Formalization Note.** `N` is a natural number and `p_d`, `x`, `τ` are reals; the formulas
are the paper's, verbatim. Division by zero (`N = 0`, `N = 1`, `p_d = 1`) returns `0` in Lean;
every theorem using these definitions assumes `N ≥ 2` and `p_d < 1` (or `p_d ≠ 1`), the cases in
which the paper's expressions are defined.
-/

/-- The expected truth-telling rate `(1/N) p_d + ((N−1)/N)((1 − x)·1 + x·p_d)` (p. 55). -/
noncomputable def expectedTruthRate (N : ℕ) (pd x : ℝ) : ℝ :=
  1 / (N : ℝ) * pd + ((N : ℝ) - 1) / (N : ℝ) * ((1 - x) * 1 + x * pd)

/-- The closed-form mixing probability `x(τ) = (p_d + (N−1) − Nτ) / ((N−1)(1 − p_d))`
(p. 55). -/
noncomputable def mixingProb (N : ℕ) (pd τ : ℝ) : ℝ :=
  (pd + ((N : ℝ) - 1) - (N : ℝ) * τ) / (((N : ℝ) - 1) * (1 - pd))

end ExpSchoolChoice


