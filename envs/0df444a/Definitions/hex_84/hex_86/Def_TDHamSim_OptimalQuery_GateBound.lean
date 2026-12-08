-- Prove2me | Definitions.hex_84.hex_86.Def_TDHamSim_OptimalQuery_GateBound
-- name    : TDHamSim_OptimalQuery_GateBound
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:00:43.091569+00:00
-- url     : https://prove2.me/theorems/84869bfc-ac51-5275-834b-5fadde444ad2
-- title:
--   Gate-count scale g = q(a+1)max{q, βT²/ε, (αT)^{3/2}/√ε} and the Õ envelope (Theorem 9, p. 26)
-- statement:
--   For $a\in\mathbb N$, reals $\alpha,\beta,T,\varepsilon$ and $q\in\mathbb N$, the **gate scale** of Theorem 9 is
--   $$g=q\,(a+1)\,\max\{q,\ \beta T^2/\varepsilon,\ (\alpha T)^{3/2}/\sqrt\varepsilon\}.$$
--   For constants $C$ and $k\in\mathbb N$ the **$\widetilde O$ envelope** is $C\,g\,\bigl(\log(2+g+1/\varepsilon)\bigr)^k$ (natural logarithm).
--
--   **Formalization Note** Theorem 9 states its gate count as $\widetilde O(g)$; the proof (p. 28) says the tilde suppresses polylogarithmic overhead from equality tests, reversible arithmetic, controls on the time-index and reuse registers and rotation synthesis. The mission reads $\widetilde O(g)$ as "at most $C g(\log(2+g+1/\varepsilon))^k$ for universal $C$ and $k$".
-- source:
--   Chen, Gao, Wang, Zhou, Time-Dependent Hamiltonian Simulation with Optimal Query Complexity, arXiv:2608.06094v1, Theorem 9 and its proof, pp. 26, 28

import Mathlib

/-!
The gate-count scale of Theorem 9 and the reading of `Õ(·)` — Chen, Gao, Wang, Zhou,
*Time-Dependent Hamiltonian Simulation with Optimal Query Complexity*, arXiv:2608.06094v1,
Theorem 9, p. 26, and the proof, p. 28 ("The tilde suppresses polylogarithmic overhead from
equality tests, reversible arithmetic, controls on the time-index and reuse registers, and
single-qubit rotation synthesis").

**Formalization Note** `Õ(g)` is read as `C · g · (log(2 + g + 1/ε))^k` with universal `C` and `k`
(polylogarithmic in the scale `g` and the precision). Natural logarithm.
-/

namespace TDHamSim.OptimalQuery

/-- `g = q(a + 1) · max{q, βT²/ε, (αT)^{3/2}/√ε}`, Theorem 9, p. 26. -/
noncomputable def gateScale (a : ℕ) (α β T ε : ℝ) (q : ℕ) : ℝ :=
  (q : ℝ) * ((a : ℝ) + 1) *
    max (max (q : ℝ) (β * T ^ 2 / ε)) ((α * T) ^ ((3 : ℝ) / 2) / Real.sqrt ε)

/-- The `Õ` envelope `C · g · (log(2 + g + 1/ε))^k`. -/
noncomputable def softO (C : ℝ) (k : ℕ) (g ε : ℝ) : ℝ :=
  C * g * Real.log (2 + g + 1 / ε) ^ k

end TDHamSim.OptimalQuery


