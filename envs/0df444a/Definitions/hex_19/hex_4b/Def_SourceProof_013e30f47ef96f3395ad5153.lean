-- Prove2me | Definitions.hex_19.hex_4b.Def_SourceProof_013e30f47ef96f3395ad5153
-- name    : SourceProof_013e30f47ef96f3395ad5153
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-25T18:25:34.35889+00:00
-- url     : https://prove2.me/theorems/194bfe8f-4740-4e1a-abe4-e7be3e33fdb2
-- title:
--   StochLean source theorem: StochLean.LocallyFinitePartition.le_of_mem_restrictFinset
-- statement:
--   Every point in the finite restriction of a locally finite partition to horizon $T$ is at most $T$.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Analysis/PathVariation/AdmissiblePartition.lean#L90-L94

import Definitions.hex_dc.hex_56.Def_StochLean_Analysis_PathVariation_AdmissiblePartition_F002
import Definitions.hex_ef.hex_24.Def_SourceProof_412fe430ffd916cdb8b0076b

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-!
# Locally finite deterministic partitions and finite-horizon restriction

An infinite partition is stored as its set of endpoints. Restriction to `[0,T]`
keeps every original endpoint in that interval and adds only `T`. Its sorted
enumeration belongs to the same finite `TimePartition` owner used by random
partitions. Admissibility uses the maximum adjacent gap, not the insufficient
nearest-neighbor mesh printed in Klenke 21.56; see the source-correction ledger.
-/

@[expose] public section

open Filter Set Finset
open scoped NNReal ENNReal Topology

namespace StochLean

namespace TimePartition

end TimePartition

namespace LocallyFinitePartition

theorem _root_.Prove2MeSourceProof.h_013e30f47ef96f3395ad5153 (P : LocallyFinitePartition) (T t : ℝ≥0)
    (ht : t ∈ P.restrictFinset T) : t ≤ T := by
  rcases ((_root_.Prove2MeSourceProof.h_412fe430ffd916cdb8b0076b P) T t).mp ht with rfl | ht
  · exact le_rfl
  · exact ht.2
end LocallyFinitePartition

end StochLean


