-- Prove2me | solution 1 for DynApproxIdx.Main.native_build_stable_errata_symbols_from_depth_bucket
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:41:42.692079+00:00
-- url     : https://prove2.me/submissions/1a142e71-c62f-4be5-b03c-d990e8a9f281

import Definitions.hex_1f.hex_e9.Def_DynApproxIdx_Main_NativeStableDepthBucketSymbols
import Theorems.hex_ed.hex_59.Thm_DynApproxIdx_Main_native_load_errata_rank_bucket
import Theorems.hex_c2.hex_37.Thm_DynApproxIdx_Main_native_build_stable_errata_symbol_routing

open DynApproxIdx.Main DynApproxIdx.Main.NativeStableDepthBucketSymbols DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativePackedSymbolRouting (arenaEnd model)
open DynApproxIdx.Main.WeightedGroups (mass)

theorem solution : NativeStableDepthBucketSymbols.Spec := by
  constructor
  · intro back σ g q parent tmp height parts bucketTable start bank i bs ids ks s ready n ts m
    let R:=cap σ
    let bucket:=bs[i]!
    let off:=mass (bs.take i)
    obtain ⟨u,fetch,depthU,countU,startU,rankWords,_,ip,ot,preserve⟩:=
      native_load_errata_rank_bucket.1 R bucketTable start bank i bs ids s ready.bucket
    have gReg : u.mem 47=g := (preserve 47 (by decide)).trans ready.base
    have bridge : Ready g bank i bs ids s u := ⟨startU,countU,depthU,gReg,rankWords,preserve⟩
    obtain ⟨c,base,d,order,trace,cb,run,fromBank,chosen,perm,stable,sorted,good,tagEq,rows,tree,
      visits,visitCount,visitOrder,visitMem,shapes,di,doo,done⟩:=
      native_build_stable_errata_symbol_routing.1 back σ g q (bank+off) parent tmp bucket.1 height parts ks u (ready.ready u bridge)
    change c ≤ (15*parts+4*height+28)*n+28+NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+
      NativeGroupAndRouteNumericTags.work n at cb
    refine ⟨4+c,base,d,order,trace,by omega,.seq fetch run,fromBank,chosen,perm,stable,sorted,
      good,tagEq,rows,tree,visits,visitCount,visitOrder,visitMem,shapes,di.trans ip,doo.trans ot,?_⟩
    intro j lowj out t
    have safe : j∉NativeErrataBucketInput.scratch := by simp [NativeErrataBucketInput.scratch];omega
    exact (done j lowj out t).trans (preserve j safe)
  · intro back
    exact ⟨native_load_errata_rank_bucket.2,native_build_stable_errata_symbol_routing.2 back⟩
