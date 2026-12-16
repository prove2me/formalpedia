-- Prove2me | Definitions.hex_b0.hex_97.Def_Chemotaxis_Paper3_IntervalDomainPersistenceGeneralMPositiveLogisticPart1
-- name    : Chemotaxis_Paper3_IntervalDomainPersistenceGeneralMPositiveLogisticPart1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:21:22.510435+00:00
-- url     : https://prove2.me/theorems/b0977be2-e7ff-5088-ac44-a2b8e9482c09
-- title:
--   Uniform Smallness at Late-Time Contact
-- statement:
--   The property requires that for every ceiling $\varepsilon>0$ there exist $T>0$ and $\delta>0$ such that for every real time $t$ satisfying
--
--   $$
--   t\ge T,\qquad \inf_{x\in[0,1]}u(t,x)\le\delta,
--   $$
--
--   the entire lifted spatial slice lies below the prescribed ceiling in absolute value. The excerpt ends before the exact pointwise comparison is displayed.
--
--   This property supplies the implication from a small spatial minimum to uniform smallness on the orbit tail for the positive-logistic first-crossing comparison.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceGeneralMPositiveLogisticPart1.lean, lines 16-23, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_e3.hex_6b.Def_Chemotaxis_Paper3_IntervalDomainPersistenceDiniCriterion
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
/-- The sole compactness/strong-maximum input needed by the faithful
positive-logistic first-crossing argument: on the orbit tail, a sufficiently
small spatial minimum forces the whole slice below any prescribed ceiling. -/
def IntervalDomainMContactSmallCeiling
    (u : ℝ → intervalDomain.Point → ℝ) : Prop :=
  ∀ eps > 0, ∃ T > 0, ∃ delta > 0,
    ∀ t, T ≤ t → intervalDomainSpatialMin u t ≤ delta →
      ∀ y, |intervalDomainLift (u t) y| ≤ eps
end
end Chemotaxis.Paper3
end


