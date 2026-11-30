-- Prove2me | Definitions.hex_13.hex_1f.Def_SourceProof_cd1d484cf4840a0b4c579db3
-- name    : SourceProof_cd1d484cf4840a0b4c579db3
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T18:51:47.131085+00:00
-- url     : https://prove2.me/theorems/131f90a4-e264-48b9-991c-ca5d28ebd9b6
-- title:
--   StochLean source theorem: StochLean.LocallyFinitePartition.quadraticVariationSum_restrict_eq_stop
-- statement:
--   The quadratic variation sum over a locally finite partition restricted to s equals the sum over its restriction to T for the path stopped at s, when s is at most T.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Analysis/PathVariation/Restriction.lean#L48-L52

import Definitions.hex_2f.hex_9c.Def_StochLean_Analysis_PathVariation_AdmissiblePartition_F005
import Definitions.hex_28.hex_1f.Def_StochLean_Analysis_PathVariation_Stopping_F000
import Definitions.hex_96.hex_16.Def_SourceProof_51202d8bd6fc2fc133a2c10d
import Definitions.hex_3e.hex_09.Def_SourceProof_564697e1323307dfe37a6d6d

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Exact transport between finite and infinite partition restrictions

Stopping an enclosing finite restriction repeats its terminal endpoint. Direct restriction
deduplicates that endpoint. Endpoint-set invariance proves exact equality of their sums.
-/

@[expose] public section

open Set
open scoped NNReal

namespace StochLean.LocallyFinitePartition

theorem _root_.Prove2MeSourceProof.h_cd1d484cf4840a0b4c579db3 (π : LocallyFinitePartition)
    {s T : ℝ≥0} (hs : s ≤ T) (f : ℝ≥0 → ℝ) :
    quadraticVariationSum (π.restrict s) f =
      quadraticVariationSum (π.restrict T) (fun t ↦ f (min t s)) :=
  _root_.Prove2MeSourceProof.h_51202d8bd6fc2fc133a2c10d ((_root_.Prove2MeSourceProof.h_564697e1323307dfe37a6d6d π) hs).symm f
end StochLean.LocallyFinitePartition


