-- Prove2me | Definitions.hex_3a.hex_35.Def_Chemotaxis_Paper3_IntervalDomainEntropyBasinEntry
-- name    : Chemotaxis_Paper3_IntervalDomainEntropyBasinEntry
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:06:04.244889+00:00
-- url     : https://prove2.me/theorems/3a354b1d-8194-5768-8fbe-2cb89a780a3b
-- title:
--   Metric on the closed interval for entropy basin entry
-- statement:
--   The spatial domain is the closed unit interval equipped with the metric inherited from $\mathbb R$.
--
--   $$
--   d(x,y)=|x-y|,\qquad x,y\in[0,1].
--   $$
--
--   This metric fixes the spatial topology used in the entropy basin entry formulation, including at both endpoints.
-- source:
--   Chemotaxis/Paper3/IntervalDomainEntropyBasinEntry.lean, lines 20-21, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_a8.hex_53.Def_Chemotaxis_PDE_Interval_IntervalDomainContinuousExtension
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Topology Set
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
local instance intervalDomainEntropyBasinMetricSpace : MetricSpace intervalDomainPoint :=
  inferInstanceAs (MetricSpace (Set.Icc (0 : ℝ) 1))
end
end Chemotaxis.Paper3
end


