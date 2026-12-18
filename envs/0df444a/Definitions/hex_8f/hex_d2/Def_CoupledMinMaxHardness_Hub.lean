-- Prove2me | Definitions.hex_8f.hex_d2.Def_CoupledMinMaxHardness_Hub
-- name    : CoupledMinMaxHardness_Hub
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T03:32:37.950665+00:00
-- url     : https://prove2.me/theorems/8fd2598b-4d38-5b8d-b529-afc0a4509a31
-- title:
--   LinVI hub: $\rho^\ast = 1/288$ single-coordinate LinVI with $\|D\|_1,\|D\|_\infty \le 1$,  \ge 1$
-- statement:
--   The hub problem of the hardness reductions of the mission: LinVI with the fixed accuracy $\rho^\ast = 1/288$ against single-component deviations, restricted to well-normalized instances.
--
--   An instance is the code of a LinVI instance $(D, c)$ of dimension $d \ge 1$ with $D \in [-1,1]^{d\times d}$, $c \in [-1,1]^d$, and with maximum absolute column and row sums $\|D\|_1 \le 1$ and $\|D\|_\infty \le 1$. An answer is the code of a rational point $z \in [0,1]^d$ such that
--
--   $$
--   (Dz + c)_i \,(t - z_i) \;\ge\; -\frac{1}{288} \qquad \text{for all } i \in [d] \text{ and } t \in [0,1].
--   $$
--
--   This is the restricted LinVI of Theorem 3.4 (second part), with the explicit constant $\rho^\ast = \kappa^2/2$ coming from threshold games with $\kappa = 1/12$. All hardness results of the mission (Theorems 3.1, 3.2, 3.4 and Corollary 3.3) are obtained by reductions from this single search problem.
--
--   **Formalization Note** It is `mkProblem LinVIInst.enc` with validity `I.Valid ∧ norm1 I.Dm ≤ 1 ∧ normInf I.Dm ≤ 1 ∧ 1 ≤ I.d` and the answer relation `IsLinVICoordSol` at accuracy `1/288`. The requirement $d \ge 1$ lets the reductions use the dimension in instance parameters such as $G = O(\sqrt d)$.
-- source:
--   Bernasconi, Castiglioni, Celli, Farina, Improved Hardness Results for Min-Max Optimization with Coupled Constraints, arXiv:2411.03248v3, Theorem 3.4 (p. 15), proof pp. 44-45

import Mathlib
import Definitions.hex_88.hex_b4.Def_CoupledMinMaxHardness_Complexity
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **The hub problem of the hardness reductions**: LinVI with accuracy `ρ∗ = 1/288` against
single-component deviations, restricted to `∥D∥₁ ≤ 1`, `∥D∥∞ ≤ 1` and dimension `d ≥ 1`
(Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Theorem 3.4, p. 15, second part;
proof on pp. 44-45). Instances are the codes of LinVI instances `(D, c)` with `D ∈ [−1,1]^{d×d}`,
`c ∈ [−1,1]^d`, `∥D∥₁, ∥D∥∞ ≤ 1` and `d ≥ 1`; answers are codes of rational
`z ∈ [0,1]^d` with `(Dz + c)ᵢ (tᵢ − zᵢ) ≥ −1/288` for all `i` and `tᵢ ∈ [0,1]`. -/
def linVIHub : TetrisHard.Rows.SearchProblem :=
  mkProblem LinVIInst.enc
    (fun I => I.Valid ∧ norm1 I.Dm ≤ 1 ∧ normInf I.Dm ≤ 1 ∧ 1 ≤ I.d)
    (fun I t => ∃ z : Fin I.d → ℚ, t = encVec z ∧
      IsLinVICoordSol I.Dm (ratPt I.c) (1 / 288) (ratPt z))

end CoupledMinMaxHardness


