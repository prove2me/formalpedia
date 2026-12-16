-- Prove2me | Definitions.hex_31.hex_9b.Def_Chemotaxis_Paper3_IntervalDomainPersistenceGeneralMDini
-- name    : Chemotaxis_Paper3_IntervalDomainPersistenceGeneralMDini
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:21:26.311107+00:00
-- url     : https://prove2.me/theorems/319bb88b-1330-53ea-893e-89d2e852fee0
-- title:
--   Lower Right Dini Inequality for General Mobility
-- statement:
--   For the density on $[0,1]$, let $z(t)=\inf_{x\in[0,1]}u(t,x)$ and let $f_m$ be the scalar logistic field with chemotactic loss of order $m$. The property requires
--
--   $$
--   f_m(z(t))\le D_+z(t)\qquad\text{for every }t>0,
--   $$
--
--   where $D_+$ denotes the lower right Dini derivative.
--
--   This condition states the scalar differential comparison for the spatial minimum without restricting the mobility exponent to one.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceGeneralMDini.lean, lines 15-20, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_00.hex_12.Def_Chemotaxis_Paper3_CompactMinDanskin
import Definitions.hex_e3.hex_6b.Def_Chemotaxis_Paper3_IntervalDomainPersistenceDiniCriterion
import Definitions.hex_53.hex_1a.Def_Chemotaxis_Paper3_IntervalDomainPersistenceGeneralMMinPoint
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
/-- Lower-right Dini inequality for the faithful general-`m` spatial minimum. -/
def GeneralMSpatialMinimumDini
    (p : CM2Params) (u : ℝ → intervalDomain.Point → ℝ) : Prop :=
  ∀ t ∈ Set.Ioi (0 : ℝ),
    generalMLogisticRhs p (intervalDomainSpatialMin u t) ≤
      compactMinLowerRightDini (intervalDomainSpatialMin u) t
end
end Chemotaxis.Paper3
end


