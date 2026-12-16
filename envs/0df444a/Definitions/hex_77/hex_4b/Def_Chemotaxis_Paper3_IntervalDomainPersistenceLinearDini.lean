-- Prove2me | Definitions.hex_77.hex_4b.Def_Chemotaxis_Paper3_IntervalDomainPersistenceLinearDini
-- name    : Chemotaxis_Paper3_IntervalDomainPersistenceLinearDini
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:21:28.894383+00:00
-- url     : https://prove2.me/theorems/774bbb29-1ddf-5451-a3ea-18cca2d96a8b
-- title:
--   Lower Right Dini Inequality for Linear Mobility
-- statement:
--   For the density on $[0,1]$, let $z(t)=\inf_{x\in[0,1]}u(t,x)$ and let $f_1$ be the scalar logistic field with linear chemotactic loss. The property requires
--
--   $$
--   f_1(z(t))\le D_+z(t)\qquad\text{for every }t>0,
--   $$
--
--   where $D_+$ denotes the lower right Dini derivative.
--
--   The property states the differential comparison condition for the spatial minimum in the linear-mobility model.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceLinearDini.lean, lines 13-17, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_00.hex_12.Def_Chemotaxis_Paper3_CompactMinDanskin
import Definitions.hex_46.hex_9a.Def_Chemotaxis_Paper3_IntervalDomainPersistenceActualLinearMinPoint
import Definitions.hex_e3.hex_6b.Def_Chemotaxis_Paper3_IntervalDomainPersistenceDiniCriterion
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
open Chemotaxis.IntervalDomain
namespace Chemotaxis.Paper3
noncomputable section
def ActualLinearSpatialMinimumDini
    (p : CM2Params) (u : ℝ → intervalDomain.Point → ℝ) : Prop :=
  ∀ t ∈ Set.Ioi (0 : ℝ),
    actualLinearLogisticRhs p (intervalDomainSpatialMin u t) ≤
      compactMinLowerRightDini (intervalDomainSpatialMin u) t
end
end Chemotaxis.Paper3
end


