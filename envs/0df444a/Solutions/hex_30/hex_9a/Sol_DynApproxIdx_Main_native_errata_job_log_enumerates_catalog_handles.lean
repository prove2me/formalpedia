-- Prove2me | solution 1 for DynApproxIdx.Main.native_errata_job_log_enumerates_catalog_handles
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:35:12.655994+00:00
-- url     : https://prove2.me/submissions/5b53064b-88c6-40a4-ac7c-284f1fbbed18

import Definitions.hex_03.hex_9d.Def_DynApproxIdx_Main_NativeErrataCatalogHandles

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataCatalogHandles
open DynApproxIdx.Main.NativeErrataRoutingLog (jobs)

theorem solution : NativeErrataCatalogHandles.Spec := by
  constructor
  · intro t tree
    induction tree generalizing t with
    | empty => rfl
    | node l key r il ir =>
      rw [jobs,List.flatMap_cons,List.flatMap_append,il,ir]
      simp only [handlesOf,StaticCatalogs.handles,List.append_assoc]
  · intro tree
    induction tree with
    | empty => rfl
    | node l key r il ir =>
      simp only [StaticCatalogs.handles,WeightedGroups.contents,List.length_append,List.length_cons,List.length_nil,il,ir]
      omega
