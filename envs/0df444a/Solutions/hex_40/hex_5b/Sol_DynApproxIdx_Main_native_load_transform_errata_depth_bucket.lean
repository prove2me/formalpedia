-- Prove2me | solution 1 for DynApproxIdx.Main.native_load_transform_errata_depth_bucket
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:43:07.510345+00:00
-- url     : https://prove2.me/submissions/efa92185-9788-42ec-8334-c9597a13a432

import Definitions.hex_34.hex_30.Def_DynApproxIdx_Main_NativeErrataLoadTransformDepthBucket
import Theorems.hex_ed.hex_59.Thm_DynApproxIdx_Main_native_load_errata_rank_bucket
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_28.hex_07.Thm_DynApproxIdx_Main_native_transform_and_publish_errata_depth_bucket

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataLoadTransformDepthBucket DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataDivergenceEntries (rowAt vectorAt)
open DynApproxIdx.Main.WeightedGroups (mass)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000

private theorem latchRoom (r : ℕ) (h : r∈([41,11] : List ℕ)) : r < 63 := by simp at h;omega

theorem solution : NativeErrataLoadTransformDepthBucket.Spec := by
  constructor
  · intro back edit R frame table i inTable start bank h bs ids ref db I s ready rows links vectors out
    let key:=bs[i]!.1
    let off:=mass (bs.take i)
    obtain ⟨floor,room⟩:=ready.frameFit
    obtain ⟨u,fetch,tag,num,ptr,words,len,ui,uo,heapU⟩:=native_load_errata_rank_bucket.1
      R inTable start bank i bs ids s ready.range
    have no (j : ℕ) (h : 128 ≤ j) : j∉NativeErrataBucketInput.scratch := by
      simp [NativeErrataBucketInput.scratch];omega
    have original (j : ℕ) (low : 128 ≤ j) : u.mem j=s.mem j := heapU j (no j low)
    have base := (heapU 63 (by decide)).trans ready.pointer
    have index := (heapU 41 (by decide)).trans ready.range.regs.2.1
    have high := ready.range.tableHi
    have iFit : i < R := by have := ready.range.range;omega
    have belongs : bs[i]!∈bs := by
      rw [List.getElem!_of_getElem? (List.getElem?_eq_getElem ready.range.range)]
      exact List.getElem_mem ready.range.range
    have keyFit : key < R := ready.range.keys _ belongs
    have caller (j : ℕ) (inRegs : j∈([41,11] : List ℕ)) : j < 63 ∧ u.mem j < R := by
      refine ⟨latchRoom j inRegs,?_⟩
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at inRegs
      rcases inRegs with rfl | rfl
      · exact index.symm ▸ iFit
      · exact tag.symm ▸ keyFit
    obtain ⟨v,latchRun,block,baseV,vi,vo,heapV⟩:=native_save_and_restore_errata_call_frame.1
      R frame 22 [41,11] u floor (by exact room) base caller
    have data : wordsAt v.mem (frame+22) [i,key] := by simpa [index,tag,key] using block
    have keep (j : ℕ) (low : j < frame+22) : v.mem j=u.mem j := heapV j (Or.inl low)
    have after (j : ℕ) (lo : 128 ≤ j) (one : j≠frame+22) (two : j≠frame+23) : v.mem j=s.mem j :=
      (heapV j (by change j < frame+22 ∨ frame+22+2 ≤ j;omega)).trans (original j lo)
    have controls : wordsAt v.mem (frame+21) [table,i,key] := by
      intro j jb
      cases j with
      | zero =>
        exact (keep _ (by omega)).trans ((original _ (by omega)).trans ready.tableAt)
      | succ j =>
        have hit : j < 2 := by change j+1 < 3 at jb;omega
        simpa only [List.getElem!_cons_succ, show frame+21+(j+1)=frame+22+j by omega] using data j hit
    have readable : Loaded frame table i key (bank+off) db.length s v :=
      ⟨baseV,(keep 8 (by omega)).trans ptr,(keep 9 (by omega)).trans (num.trans (len.trans ready.count.symm)),
        (keep 11 (by omega)).trans tag,controls,after⟩
    obtain ⟨a,d,ab,run,amount,updated,baseD,record,refs,body,meaning,di,doo,done⟩:=
      native_transform_and_publish_errata_depth_bucket.1 back edit R frame (bank+off) key table i h ref db I v
        (ready.decode v readable)
    exact ⟨4+(2+a),d,by omega,.seq fetch (.seq latchRun run),amount,updated,baseD,record,refs,body,meaning,
      di.trans (vi.trans ui),doo.trans (vo.trans uo),fun j low no20 no22 no23 outside safe=>
        (done j low no20 outside safe).trans (after j low no22 no23)⟩
  · intro back
    exact ⟨native_load_errata_rank_bucket.2,(native_save_and_restore_errata_call_frame.2.2 22 [41,11] latchRoom).1,
      native_transform_and_publish_errata_depth_bucket.2 back⟩
