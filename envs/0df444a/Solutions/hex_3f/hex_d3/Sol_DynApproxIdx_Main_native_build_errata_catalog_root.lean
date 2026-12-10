-- Prove2me | solution 1 for DynApproxIdx.Main.native_build_errata_catalog_root
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:17:37.626192+00:00
-- url     : https://prove2.me/submissions/0cc3a00f-f7a4-4ab8-9500-ea770c669231

import Definitions.hex_14.hex_bf.Def_DynApproxIdx_Main_NativeErrataCatalogRoot
import Theorems.hex_78.hex_a0.Thm_DynApproxIdx_Main_native_find_compact_majority_reference
import Theorems.hex_41.hex_a9.Thm_DynApproxIdx_Main_native_build_errata_depth_routing_from_catalog

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataCatalogRoot DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeCompactMajorityStep (rawKeys)
open DynApproxIdx.Main.NativePackedSymbolRouting (model)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem solution : NativeErrataCatalogRoot.Spec := by
  constructor
  · intro back σ g h q table pieces depth allowance parts name inv ys I s ready n r ts m
    obtain ⟨a,u,ab,find,_,_,_,reference,inRange,valid,ip,ot,preserve⟩:=native_find_compact_majority_reference.1
      back σ g h q table pieces depth allowance parts name inv ys I s ready.majority
    let rank:=u.mem (g+20)
    let keep:=u.mem (g+22)
    have bound : rank < ys.length := inRange ready.rows
    let key:=ys[rank]
    have atKey : ys[rank]?=some key := List.getElem?_eq_getElem bound
    have raw : (rawKeys back ys)[rank]?.getD [] = key.text back := by
      rw [rawKeys,List.getElem?_toArray,List.getElem?_map,atKey]
      rfl
    have eq : (key.text back).take keep=r := by
      change ((rawKeys back ys)[rank]?.getD []).take keep=r at reference
      rwa [raw] at reference
    obtain ⟨J,core⟩:=ready.decode u valid rank keep key atKey rfl rfl eq
    obtain ⟨b,base,d,order,bb,run,bank,chosen,perm,indices,weights,tagEq,rows,tree,di,doo,selected,done⟩:=
      native_build_errata_depth_routing_from_catalog.1 back σ g h q table rank keep pieces depth parts
        name inv key ys J u core
    have agree : ys.map (NativeErrataDepthTag.tag back key keep)=ts := by
      exact List.map_congr_left (fun k _=>by change ErrataDivergence.lcp ((key.text back).take keep) (k.text back) = _;rw [eq])
    rw [agree] at bb weights tagEq rows tree
    change a ≤ NativeCompactMajorityControl.work n pieces parts allowance at ab
    change b ≤ NativeErrataDepthTags.work n pieces parts+28+6*n+
      NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+NativeGroupAndRouteNumericTags.work n at bb
    exact ⟨a+b,base,rank,keep,key,d,order,by omega,.seq find run,atKey,eq,selected _ (by simp),selected _ (by simp),
      bank,chosen,perm,indices,weights,tagEq,rows,tree,di.trans ip,doo.trans ot,
      fun j low off first second=>(done j low off second).trans (preserve j first)⟩
  · intro back
    exact ⟨native_find_compact_majority_reference.2 back,native_build_errata_depth_routing_from_catalog.2 back⟩
