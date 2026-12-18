-- Prove2me | Definitions.hex_4e.hex_f4.Def_IncentInfoAcq_OptimalCutoff
-- name    : IncentInfoAcq_OptimalCutoff
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:39.169727+00:00
-- url     : https://prove2.me/theorems/4ef41b51-3d8b-5fcb-9570-ab1b80b956dd
-- title:
--   The minimum participating cutoff $\bar d$ and the Theorem 2 cutoff $d^*$
-- statement:
--   $\bar d = \min\{d \ge 0 \mid \pi(d) \ge 0\}$ is the minimum cutoff that satisfies IR, and
--   $$d^* = \min\{d \ge \bar d \mid \lambda(d)\, d \ge \eta^{-1}(1)\}.$$
--   `IsDbar ϕ c d̄` says the first minimum exists and equals $\bar d$; `IsDstar ϕ c d*` says both minima exist and the second equals $d^*$ (Appendix A writes $d^*(c)$).
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, §4.2, p. 17; Theorem 2, p. 17; Appendix A, p. 35

import Mathlib
import Definitions.hex_9f.hex_b1.Def_IncentInfoAcq_AgentProblem
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity

namespace IncentInfoAcq

/-- `d̄ = min{d ≥ 0 | π(d) ≥ 0}`, the **minimum cutoff satisfying IR** (arXiv:2410.13978v5, §4.2,
p. 17); `IsDbar ϕ c d̄` says that this minimum exists and equals `d̄`. -/
def IsDbar (ϕ c : ℝ → ℝ) (dbar : ℝ) : Prop :=
  IsLeast {d | 0 ≤ d ∧ Participates ϕ c (cutoff d)} dbar

/-- `d* = min{d ≥ d̄ | λ(d) d ≥ η⁻¹(1)}`, the **Theorem 2 cutoff** (arXiv:2410.13978v5, Theorem 2,
p. 17; Appendix A writes `d*(c)`, p. 35); `IsDstar ϕ c d*` says that `d̄` and this minimum exist and
the minimum equals `d*`. -/
def IsDstar (ϕ c : ℝ → ℝ) (dstar : ℝ) : Prop :=
  ∃ dbar, IsDbar ϕ c dbar ∧
    IsLeast {d | dbar ≤ d ∧ etaInv ϕ 1 ≤ inducedPrecision ϕ c (cutoff d) * d} dstar

end IncentInfoAcq


