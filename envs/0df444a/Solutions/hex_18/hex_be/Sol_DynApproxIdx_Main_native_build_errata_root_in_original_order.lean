-- Prove2me | solution 1 for DynApproxIdx.Main.native_build_errata_root_in_original_order
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:41:40.907828+00:00
-- url     : https://prove2.me/submissions/da6f48f7-ee91-452c-9802-3144a4cdfe2a

import Definitions.hex_ec.hex_ab.Def_DynApproxIdx_Main_NativeOriginalOrderErrataRoot
import Theorems.hex_78.hex_a0.Thm_DynApproxIdx_Main_native_find_compact_majority_reference
import Theorems.hex_91.hex_53.Thm_DynApproxIdx_Main_majority_reference_is_permutation_invariant
import Theorems.hex_e7.hex_ea.Thm_DynApproxIdx_Main_native_rebind_errata_majority_to_original_order
import Theorems.hex_0f.hex_d1.Thm_DynApproxIdx_Main_native_build_stable_errata_depth_routing

open DynApproxIdx.Main DynApproxIdx.Main.NativeOriginalOrderErrataRoot DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeCompactMajorityStep (rawKeys)
open DynApproxIdx.Main.NativePackedSymbolRouting (model)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem solution : NativeOriginalOrderErrataRoot.Spec := by
  constructor
  · intro back σ g h q sorted table pieces depth allowance parts name inv xs ys I s ready n r ts m
    obtain ⟨a,u,ab,find,_,_,_,reference,inRange,valid,ip,ot,preserve⟩:=native_find_compact_majority_reference.1
      back σ g h q sorted pieces depth allowance parts name inv ys I s ready.majority
    let rank:=u.mem (g+20)
    let keep:=u.mem (g+22)
    have len : ys.length=n := ready.sameRows.length_eq.symm
    have bound : rank < ys.length := inRange (by rw [len];exact ready.rows)
    let key:=ys[rank]
    have atKey : ys[rank]?=some key := List.getElem?_eq_getElem bound
    have raw : (rawKeys back ys)[rank]?.getD [] = key.text back := by
      rw [rawKeys,List.getElem?_toArray,List.getElem?_map,atKey]
      rfl
    have heavy : MajorityReference.heavy (rawKeys back xs).toList =
        MajorityReference.heavy (rawKeys back ys).toList := by
      apply (majority_reference_is_permutation_invariant _ _ ?_).2
      simpa only [rawKeys,List.toList_toArray] using ready.sameRows.map (NativeLexCatalogOrder.Key.text back)
    have eq : (key.text back).take keep=r := by
      change ((rawKeys back ys)[rank]?.getD []).take keep=_ at reference
      rw [raw,←heavy] at reference
      exact reference
    obtain ⟨row,rebind,decode⟩:=ready.decode u valid rank keep key atKey rfl rfl eq
    obtain ⟨v,rebound,vg,vt,vr,vrow,vi,vo,frame⟩:=native_rebind_errata_majority_to_original_order.1
      (cap σ) g sorted table rank n row u rebind
    obtain ⟨J,core⟩:=decode v vg vt vr vrow frame
    obtain ⟨b,base,d,order,trace,bb,run,bank,chosen,perm,stable,indices,weights,tagEq,rows,tree,
      visits,visitCount,visitOrder,visitMem,shapes,di,doo,selected,done⟩:=
      native_build_stable_errata_depth_routing.1 back σ g h q table n keep pieces depth parts name inv key xs J v core
    have agree : xs.map (NativeErrataDepthTag.tag back key keep)=ts := by
      exact List.map_congr_left (fun k _=>by change ErrataDivergence.lcp ((key.text back).take keep) (k.text back) = _;rw [eq])
    rw [agree] at bb stable weights tagEq rows tree visits visitCount visitOrder shapes
    have vk : v.mem (g+22)=keep := by
      have disjoint:=rebind.apart
      exact frame _ (by have:=rebind.header.1;omega) (by omega) (by omega) (by omega)
    change a ≤ NativeCompactMajorityControl.work ys.length pieces parts allowance at ab
    rw [len] at ab
    change b ≤ NativeErrataDepthTags.work n pieces parts+28+6*n+
      NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+NativeGroupAndRouteNumericTags.work n at bb
    exact ⟨a+(4+b),base,rank,keep,key,d,order,trace,by omega,.seq find (.seq rebound run),atKey,eq,
      (selected _ (by simp)).trans vr,(selected _ (by simp)).trans vk,(selected _ (by simp)).trans vt,
      bank,chosen,perm,stable,indices,weights,tagEq,rows,tree,visits,visitCount,visitOrder,visitMem,shapes,
      di.trans (vi.trans ip),doo.trans (vo.trans ot),
      fun j low off first second ne24 ne20 noRow=>
        (done j low off second).trans ((frame j (by omega) ne24 ne20 noRow).trans (preserve j first))⟩
  · intro back
    exact ⟨native_find_compact_majority_reference.2 back,native_rebind_errata_majority_to_original_order.2,
      native_build_stable_errata_depth_routing.2 back⟩
