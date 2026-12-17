-- Prove2me | Definitions.hex_d5.hex_2b.Def_Sublemma_Rem_mo_368608
-- name    : Sublemma_Rem_mo_368608
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:09.428825+00:00
-- url     : https://prove2.me/theorems/d52b52d3-57f0-5325-9e7d-0d16233482bc
-- title:
--   Helpers for mo:368608
-- statement:
--   Lean definitions for Sublemma.MO.mo_368608.
--
--   Source: https://mathoverflow.net/questions/368608
-- source:
--   https://mathoverflow.net/questions/368608

import Mathlib

set_option autoImplicit false

namespace Problem

open MeasureTheory Set Function Topology

def NullBallFrontiers {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (d : MetricSpace X) (p : X) : Prop :=
  d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X) ∧
    ∀ r : ℝ, 0 < r → μ (frontier (@Metric.ball X d.toPseudoMetricSpace p r)) = 0

end Problem


