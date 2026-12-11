-- Prove2me | solution 1 for DynApproxIdx.Main.native_transform_and_publish_errata_depth_bucket
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:41:45.255359+00:00
-- url     : https://prove2.me/submissions/a9523741-379f-4040-bd89-f9afd86129ff

import Definitions.hex_33.hex_2b.Def_DynApproxIdx_Main_NativeErrataTransformDepthBucket
import Theorems.hex_ac.hex_94.Thm_DynApproxIdx_Main_native_prepare_errata_payload_call
import Theorems.hex_03.hex_54.Thm_DynApproxIdx_Main_native_emit_packed_errata_bucket_copies
import Theorems.hex_44.hex_ac.Thm_DynApproxIdx_Main_native_commit_errata_payload_bucket

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataTransformDepthBucket DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataBucketCopies (contents labels Recorded)
open DynApproxIdx.Main.NativeErrataDivergenceEntries (rowAt vectorAt)
open DynApproxIdx.Main.NativeErrataPayloadCommit (record)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000

private theorem maxForms (edit : Bool) (d r k : ℕ) :
    (NativeErrataDivergenceEntries.forms edit d r k).length ≤ 3 := by
  by_cases refOk : d < r <;> by_cases keyOk : d < k <;> cases edit <;>
    simp [NativeErrataDivergenceEntries.forms,NativeErrataPayload.forms,refOk,keyOk]

private theorem sizeLimit (back edit : Bool) (ref : NativeLexCatalogOrder.Key)
    (db : List NativePublishTerminalCatalog.Entry) : (contents back edit ref db).length ≤ 3*db.length := by
  induction db with
  | nil => simp [contents]
  | cons x xs ih =>
    have use:=maxForms edit (NativeErrataBucketCopies.depth back ref x) (ref.text back).length (x.key.text back).length
    change ((NativeErrataBucketCopies.recipe back edit ref x).map (fun f=>(x,f))++contents back edit ref xs).length ≤ 3*(xs.length+1)
    rw [List.length_append,List.length_map]
    change (NativeErrataBucketCopies.recipe back edit ref x).length ≤ 3 at use
    omega

private theorem highOutside {j : ℕ} (hj : 128 ≤ j) : j∉NativeErrataBucketCopies.scratch := by
  simp [NativeErrataBucketCopies.scratch,NativeErrataPayloadRowInput.scratch,NativeErrataDivergenceEntries.scratch,
    NativeConstructErrataEntry.scratch,NativeCatalogSliceBatch.scratch,NativeCatalogSliceWindow.scratch]
  omega

theorem solution : NativeErrataTransformDepthBucket.Spec := by
  constructor
  · intro back edit R frame ordered depth table i h ref db I s ready rows links vectors out
    obtain ⟨floor,room⟩:=ready.frameFit
    obtain ⟨loTable,hiTable⟩:=ready.reach
    obtain ⟨ord,dep,count⟩:=ready.counts
    obtain ⟨frameS,rankS,countS,depS⟩:=ready.registers
    obtain ⟨payload,commit⟩:=ready.memories
    have bound : out.length ≤ 3*db.length := sizeLimit back edit ref db
    obtain ⟨u,prep,regs,ui,uo,heapU⟩:=native_prepare_errata_payload_call.1 R frame ordered db.length depth h s
      floor (by omega) frameS rankS countS depS ord (by omega) dep ready.values payload
    obtain ⟨a,v,ab,body,nv,refs,written,_,vi,vo,heapV⟩:=native_emit_packed_errata_bucket_copies.2.1
      back edit R ordered h.parent rows links vectors h.stride h.scratch ref db I u (ready.decode u regs heapU)
    obtain ⟨rBase,_,_,_,_,_,_,_,_,rLink,_,_,rWritten⟩:=regs
    obtain ⟨safeRow,safeLink,safeVector,safeScratch⟩:=ready.allocation
    have scratchA (j : ℕ) (lo : 128 ≤ j) (hi : j < frame+24) : v.mem j=s.mem j := by
      refine (heapV j (highOutside lo) (Or.inl ?_) (Or.inl ?_) (Or.inl ?_) (Or.inl ?_)).trans (heapU j lo)
      · change j < h.rows+4*h.written;omega
      · omega
      · change j < h.vectors+h.stride*h.written;omega
      · omega
    have saveCommit : wordsAt v.mem (frame+21) [table,i,depth] := by
      intro j jb
      change j < 3 at jb
      exact (scratchA _ (by omega) (by omega)).trans (commit j jb)
    have carryReg (j : ℕ) (small : j < 128) (free : j∉NativeErrataBucketCopies.scratch) : v.mem j=u.mem j :=
      heapV j free (Or.inl (by change j < h.rows+4*h.written;omega)) (Or.inl (by omega)) (Or.inl (by change j < h.vectors+h.stride*h.written;omega)) (Or.inl (by omega))
    obtain ⟨d,final,recordD,endD,baseD,di,doo,heapD⟩:=native_commit_errata_payload_bucket.1
      R frame table i depth links h.written out.length v floor room loTable hiTable ready.tableApart dep ready.linkFit
      (by omega) ((carryReg 63 (by decide) (by decide)).trans rBase)
      ((carryReg 52 (by decide) (by decide)).trans rLink) ((carryReg 55 (by decide) (by decide)).trans rWritten)
      nv saveCommit
    have semantic := native_emit_packed_errata_bucket_copies.1 back edit ref db ready.refReady ready.sourceReady
    obtain ⟨rowAbove,linkAbove,vectorAbove,_⟩:=ready.recordBelow
    have unchanged (j : ℕ) (above : frame+24 ≤ j) (tableBelow : record table i+3 ≤ j) : d.mem j=v.mem j :=
      heapD j (by omega) (by omega) (Or.inr tableBelow)
    have linkKeep (j : ℕ) : d.mem (links+j)=v.mem (links+j) := unchanged _ (by omega) (by omega)
    refine ⟨15+(a+8),d,by omega,.seq prep (.seq body final),bound,endD,baseD,recordD,
      fun j jb=>(linkKeep j).trans (refs j jb),?_,semantic,di.trans (vi.trans ui),doo.trans (vo.trans uo),?_⟩
    · intro j x f atRow
      obtain ⟨pointer,head,vec⟩:=written j x f atRow
      refine ⟨(linkKeep j).trans pointer,?_,?_⟩
      · intro k kb
        refine (unchanged _ ?_ ?_).trans (head k kb)
        · dsimp [NativeErrataDivergenceEntries.makeEntry,rows,rowAt];omega
        · dsimp [NativeErrataDivergenceEntries.makeEntry,rows,rowAt];omega
      · intro k kb
        refine (unchanged _ ?_ ?_).trans (vec k kb)
        · dsimp [NativeErrataDivergenceEntries.makeEntry,vectors,vectorAt];omega
        · dsimp [NativeErrataDivergenceEntries.makeEntry,vectors,vectorAt];omega
    · intro j hj ne off safe
      exact (heapD j hj ne off).trans ((heapV j (highOutside hj) safe.1 safe.2.1 safe.2.2.1 safe.2.2.2).trans (heapU j hj))
  · intro back
    exact ⟨native_prepare_errata_payload_call.2,native_emit_packed_errata_bucket_copies.2.2 back,native_commit_errata_payload_bucket.2⟩
