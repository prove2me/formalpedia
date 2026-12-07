-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.rationalSkeleton_measurable
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T02:49:24.186273+00:00
-- url     : https://prove2.me/submissions/29b43960-e160-4288-9907-678f0bcdda6d

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_31.hex_f5.Def_Kyprianou_Ch10_Draft_SkeletonExt
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical
open Kyprianou.Ch10 Kyprianou.Ch10.Draft

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (Y : Kyprianou.Ch10.CSBPRaw Ω) :
    Measurable (Kyprianou.Ch10.Draft.skeleton Y) := by
  apply measurable_pi_lambda
  intro q
  exact Y.measurable_coordinate q
