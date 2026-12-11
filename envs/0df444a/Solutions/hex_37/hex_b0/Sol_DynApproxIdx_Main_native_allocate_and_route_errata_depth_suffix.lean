-- Prove2me | solution 1 for DynApproxIdx.Main.native_allocate_and_route_errata_depth_suffix
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:52:28.104346+00:00
-- url     : https://prove2.me/submissions/2ecfdc5b-ad42-4ff2-9348-36c4405fa692

import Definitions.hex_6e.hex_8e.Def_DynApproxIdx_Main_NativeErrataAllocateDepthSuffix
import Theorems.hex_ed.hex_59.Thm_DynApproxIdx_Main_native_load_errata_rank_bucket
import Theorems.hex_5e.hex_f0.Thm_DynApproxIdx_Main_native_allocate_errata_payload_slab
import Theorems.hex_72.hex_a9.Thm_DynApproxIdx_Main_native_prepare_errata_suffix_header
import Theorems.hex_80.hex_6a.Thm_DynApproxIdx_Main_native_build_errata_depth_suffix_symbols
import Theorems.hex_9a.hex_7c.Thm_DynApproxIdx_Main_native_retain_errata_frame_pointer

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataAllocateDepthSuffix DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeErrataAllocatePayload (Allocated limit)
open DynApproxIdx.Main.NativePackedSymbolRouting (ranks other buckets projection queue nodes tags)
set_option maxHeartbeats 1500000

theorem solution : NativeErrataAllocateDepthSuffix.Spec := by
  constructor
  · intro back x bs ids h majority db I s ready
    obtain ⟨floor,frameFit,frameBefore,gLow,gFit⟩:=ready.limits
    obtain ⟨size,countFit⟩:=ready.count
    obtain ⟨allocationFit,strideFit⟩:=ready.allocation
    obtain ⟨base,gAt,startAt⟩:=ready.controls
    obtain ⟨spillAfter,spillFit,off,spillApart⟩:=ready.restrictions
    have spillLo : 128 ≤ x.spill := by omega
    obtain ⟨u,read,_,number,_,_,exactSize,ui,uo,heapU⟩:=native_load_errata_rank_bucket.1
      (cap x.σ) x.table x.original x.bank x.index bs ids s ready.read
    have noLoad (j : ℕ) (lo : 128 ≤ j) : u.mem j=s.mem j := by
      apply heapU
      simp [NativeErrataBucketInput.scratch]
      omega
    have origin : wordsAt u.mem (x.frame+12) h.words :=
      fun j jb=>(noLoad _ (by omega)).trans (ready.source j jb)
    let cfg:=Allocated h x.start db.length
    obtain ⟨v,reserve,header,cursor,v63,countV,vi,vo,heapV⟩:=native_allocate_errata_payload_slab.1
      (cap x.σ) x.frame x.start db.length h u floor frameFit frameBefore allocationFit strideFit ((heapU 63 (by decide)).trans base)
      (number.trans (exactSize.trans size.symm)) ((noLoad _ (by omega)).trans startAt) origin
    have preserved (j : ℕ) (lo : 128 ≤ j) (n16 : j≠x.frame+16) (n17 : j≠x.frame+17) (n18 : j≠x.frame+18)
        (n20 : j≠x.frame+20) (n52 : j≠x.frame+52) : v.mem j=s.mem j := by
      refine (heapV _ ?_ n16 n17 n18 n20 n52).trans (noLoad j lo)
      simp [NativeErrataAllocatePayload.scratch]
      omega
    have gV := (preserved (x.frame+39) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans gAt
    have links : v.mem (x.frame+17)=cfg.links := by
      simpa [NativeErrataPayloadInvoke.Header.words,cfg,Nat.add_assoc] using header 5 (by simp [NativeErrataPayloadInvoke.Header.words])
    have cellFit : cfg.links < cap x.σ := by
      change x.start+12*db.length < cap x.σ
      unfold limit NativeErrataAllocatePayload.vectors at allocationFit
      omega
    obtain ⟨w,init,w63,wG,wN,wLinks,wi,wo,heapW⟩:=native_prepare_errata_suffix_header.1
      (cap x.σ) x.frame x.g db.length cfg.links v floor (by omega) gFit countFit cellFit v63 gV countV links
    obtain ⟨t,save,saved,t63,ti,to_,heapT⟩:=native_retain_errata_frame_pointer.1 (cap x.σ) x.spill x.frame w
      spillLo spillFit (by omega) w63
    have onLocals (j : ℕ) (mem : j∈[x.frame+32,x.frame+34,x.frame+41,x.frame+52]) : t.mem j=w.mem j :=
      heapT _ (spillApart _ mem)
    have allocatedHeader : wordsAt t.mem (x.frame+12) cfg.words := by
      intro j jb
      have jFit : j < 9 := by simpa [NativeErrataPayloadInvoke.Header.words] using jb
      exact (heapT _ (by omega)).trans ((heapW _ ⟨by omega,by omega,by omega⟩).trans (header j jb))
    have storedG : t.mem (x.frame+32)=x.g := (onLocals _ (by simp)).trans wG
    have storedN : t.mem (x.frame+34)=db.length := (onLocals _ (by simp)).trans wN
    have storedLinks : t.mem (x.frame+41)=cfg.links := (onLocals _ (by simp)).trans wLinks
    have atEnd : t.mem (x.frame+52)=limit x.start db.length h.stride :=
      (onLocals _ (by simp)).trans ((heapW _ ⟨by omega,by omega,by omega⟩).trans cursor)
    have startBuild := ready.build t t63 allocatedHeader storedG storedN storedLinks atEnd
    obtain ⟨a,bank,y,ids',log,ab,build,whereBank,bankY,perm,ord,stored,good,tagged,records,tree,visits,logLength,logPerm,logWords,
      shape,rows,yi,yo,heapY⟩:=native_build_errata_depth_suffix_symbols.1 back x.σ x.frame x.g x.q x.tmp x.height x.parts
        x.table x.original x.bank x.index bs ids cfg majority db I t startBuild
    have scope (j : ℕ) (lo : 128 ≤ j) (allowed : Unchanged x cfg db.length j) : y.mem j=t.mem j :=
      heapY j lo allowed.1.1 allowed.1.2 allowed.2
    have ySaved : y.mem x.spill=x.frame := (scope _ spillLo (off _ (by simp))).trans saved
    obtain ⟨d,recover,d63,di,doo,heapD⟩:=native_retain_errata_frame_pointer.2.1 (cap x.σ) x.spill x.frame y
      spillLo spillFit (by omega) ySaved
    have same (j : ℕ) (lo : 128 ≤ j) : d.mem j=y.mem j := heapD j (by omega)
    have kept (j : ℕ) (mem : j∈[x.spill,x.frame+32,x.frame+34,x.frame+41,x.frame+52]) : d.mem j=t.mem j := by
      have jLo : 128 ≤ j := by simp at mem;omega
      exact (same j jLo).trans (scope j jLo (off j mem))
    have refsKept (j : ℕ) (jb : j < ((List.range db.length).map
        (NativeErrataDivergenceEntries.rowAt (NativeErrataDivergenceEntries.rowAt cfg.rows cfg.written))).length) :
        128 ≤ cfg.links+cfg.written+j := by
      have k : j < db.length := by simpa using jb
      exact (startBuild.preserveRefs j k).1
    let image : Image back x h majority bs[x.index]!.1 db d := {
      bank:=bank,order:=ids',trace:=log,symbols:=_
      frameReg:=d63
      control:=⟨(kept _ (by simp)).trans storedG,(kept _ (by simp)).trans storedN,
        (kept _ (by simp)).trans storedLinks,(kept _ (by simp)).trans atEnd⟩
      selected:=⟨whereBank,(same _ (by omega)).trans bankY⟩
      rankPerm:=perm,rankOrder:=ord
      rankWords:=fun i ib=>(same _ (by rcases whereBank with eq | eq <;> rw [eq] <;> simp only [ranks,other,tags] <;> omega)).trans (stored i ib)
      good:=good,grouping:=rfl
      bucketWords:=fun i ib=>(same _ (by unfold buckets projection other ranks tags;omega)).trans (records i ib)
      nodeWords:=fun i ib=>(same _ (by unfold nodes queue buckets projection other ranks tags;omega)).trans (tree i ib)
      visits:=visits,traceLength:=logLength,tracePerm:=logPerm
      traceWords:=fun i ib=>(same _ (by unfold queue buckets projection other ranks tags;omega)).trans (logWords i ib)
      shapes:=shape
      rows:=by
        refine ⟨fun j jb=>(same _ (refsKept j jb)).trans (rows.1 j jb),?_⟩
        intro i z seen
        obtain ⟨atDesc,atVec,text,owner⟩:=rows.2 i z seen
        obtain ⟨descFit,vecFit⟩:=startBuild.preserveRows i z seen
        exact ⟨fun j jb=>(same _ (descFit j jb).1).trans (atDesc j jb),
          fun j jb=>(same _ (vecFit j jb).1).trans (atVec j jb),text,owner⟩ }
    have duration : 4+(10+(3+(1+(a+1)))) ≤ work back x h majority bs[x.index]!.1 db := by
      unfold work
      dsimp [cfg,Allocated] at ab ⊢
      omega
    exact ⟨4+(10+(3+(1+(a+1)))),d,duration,.seq read (.seq reserve (.seq init (.seq save (.seq build recover)))),
      ⟨image⟩,di.trans (yi.trans (ti.trans (wi.trans (vi.trans ui)))),doo.trans (yo.trans (to_.trans (wo.trans (vo.trans uo))))⟩
  · intro back x
    exact ⟨native_load_errata_rank_bucket.2,native_allocate_errata_payload_slab.2,native_prepare_errata_suffix_header.2,
      native_retain_errata_frame_pointer.2.2 x.spill _ (native_build_errata_depth_suffix_symbols.2 back)⟩
