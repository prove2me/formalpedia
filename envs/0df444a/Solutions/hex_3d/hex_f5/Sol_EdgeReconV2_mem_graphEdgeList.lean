-- Prove2me | solution 1 for EdgeReconV2.mem_graphEdgeList
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:25:27.735739+00:00
-- url     : https://prove2.me/submissions/2a3fea95-2eee-4013-b257-1c97dbdca5aa

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85
import Theorems.hex_7d.hex_3d.Thm_EdgeReconV2_mem_allPairs

open EdgeReconV2 EdgeReconV2.Perm

theorem solution {n : Nat} (G : SimpleGraph n) (e : Fin n × Fin n) :
    e ∈ graphEdgeList G ↔ e.1.val < e.2.val ∧ G.adj e.1 e.2 = true := by
  unfold graphEdgeList
  rw [List.mem_filter, mem_allPairs]
