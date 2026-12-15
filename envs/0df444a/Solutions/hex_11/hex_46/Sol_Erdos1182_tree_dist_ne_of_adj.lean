-- Prove2me | solution 1 for Erdos1182.tree_dist_ne_of_adj
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:57:08.488252+00:00
-- url     : https://prove2.me/submissions/ac1dee0f-07f2-43cc-9fc7-6e3bb72b54d6

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic

open Finset
open Erdos1182
variable {V : Type*} {T : SimpleGraph V}
theorem solution (hT : T.IsTree) (r : V) {u v : V} (huv : T.Adj u v) :
    T.dist r u ≠ T.dist r v := by
  classical
  intro hd
  obtain ⟨pu, hpu, hlu⟩ := hT.connected.exists_path_of_dist r u
  obtain ⟨pv, hpv, hlv⟩ := hT.connected.exists_path_of_dist r v
  by_cases hu : u ∈ pv.support
  · have h1 := SimpleGraph.Walk.length_takeUntil_lt_length hu huv.ne
    have h2 := SimpleGraph.dist_le (pv.takeUntil u hu)
    lia
  · have hv := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hpu hpv huv hu
    have h1 := SimpleGraph.Walk.length_takeUntil_lt_length hv huv.ne'
    have h2 := SimpleGraph.dist_le (pu.takeUntil v hv)
    lia
