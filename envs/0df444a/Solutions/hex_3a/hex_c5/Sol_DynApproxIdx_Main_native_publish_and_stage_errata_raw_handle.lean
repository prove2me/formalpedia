-- Prove2me | solution 1 for DynApproxIdx.Main.native_publish_and_stage_errata_raw_handle
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:50:14.548049+00:00
-- url     : https://prove2.me/submissions/62e40143-3412-46ab-80ba-174f85c88c9a

import Definitions.hex_f3.hex_c9.Def_DynApproxIdx_Main_NativeErrataPublishRawHandle
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_8b.hex_10.Thm_DynApproxIdx_Main_native_stage_errata_raw_handle
import Theorems.hex_38.hex_c9.Thm_DynApproxIdx_Main_native_publish_errata_catalog_at_cursor

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataPublishRawHandle DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 1500000

private theorem restoreControls {R frame k : ℕ} {rs xs : List ℕ} {s : NatState}
    (space : 128 ≤ frame) (fit : frame+k+rs.length < R) (base : s.mem 63=frame)
    (eq : xs.length=rs.length) (nd : rs.Nodup) (range : ∀ r∈rs,r < 63) (values : ∀ x∈xs,x < R)
    (stored : wordsAt s.mem (frame+k) xs) :
    ∃ d,BEval R (NativeErrataCallFrame.restore k rs) s rs.length d ∧
      rs.map d.mem=xs ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀ j,j∉rs → d.mem j=s.mem j) := by
  obtain ⟨d,run,valuesD,baseD,ip,ot,preserve⟩:=native_save_and_restore_errata_call_frame.2.1 R frame k rs xs s
    space fit base eq nd range values stored
  refine ⟨d,run,?_,baseD,ip,ot,?_⟩
  · apply List.ext_getElem?
    intro i
    by_cases inRange : i < rs.length
    · have h : i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_getElem inRange,List.getElem?_eq_getElem h]
      exact congrArg some (valuesD i rs[i] xs[i] (List.getElem?_eq_getElem inRange) (List.getElem?_eq_getElem h))
    · have h : ¬ i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
      rfl
  · exact preserve


open DynApproxIdx.Main.NativeErrataTaskStackIO (slot)
open DynApproxIdx.Main.NativeErrataQueuePayload (result)

private theorem storeSource {R frame hold cursor n : ℕ} (s : NatState) (floor : 128 ≤ frame)
    (holdFit : frame+hold+2 < R) (cursorAddr : frame+52 < R) (ptr : s.mem 63=frame)
    (value : s.mem (frame+52)=cursor) (size : s.mem 9=n) (dataFits : cursor<R ∧ n<R) :
    ∃ u,BEval R (saveInput hold) s 2 u ∧ u.mem 63=frame ∧ wordsAt u.mem (frame+hold) [cursor,n] ∧
      u.input=s.input ∧ u.output=s.output ∧ ∀j,j<frame+hold ∨ frame+hold+2≤j → u.mem j=s.mem j := by
  let addr:=NativeErrataCallFrame.address
  let v:=s.put (frame+hold) cursor
  have addrEq (k : ℕ) : (addr k).eval s.mem=frame+k := by
    change s.mem 63+k=_
    rw [ptr]
  have addrSmall (k : ℕ) (fit : frame+k<R) : (addr k).small R s.mem := by
    exact ⟨⟨Or.inl (by decide),ptr.symm ▸ (by omega : frame<R)⟩,by change k<R;omega⟩
  have low : 128 ≤ (addr hold).eval s.mem := by rw [addrEq];omega
  have expr : (Expr.load (addr 52)).small R s.mem := by
    refine ⟨addrSmall 52 cursorAddr,?_⟩
    rw [addrEq,value]
    exact ⟨Or.inr (by omega),dataFits.1⟩
  have save : BEval R (.store (addr hold) (.load (addr 52))) s 1 v := by
    have hz : (Expr.load (addr 52)).eval s.mem=cursor := by
      change s.mem ((addr 52).eval s.mem)=_
      rw [addrEq,value]
    change BEval R (.store (addr hold) (.load (addr 52))) s 1 (s.put (frame+hold) cursor)
    rw [←addrEq hold,←hz]
    exact .store (addrSmall hold (by omega)) (Or.inr low) expr
  have unchanged (j : ℕ) (ne : j≠frame+hold) : v.mem j=s.mem j := by simp [v,NatState.put,Function.update_of_ne ne]
  have v63 := (unchanged 63 (by omega)).trans ptr
  have v9 := (unchanged 9 (by omega)).trans size
  have one (j : ℕ) (h : j∈([9] : List ℕ)) : j<63 ∧ v.mem j<R := by simp at h;subst j;exact ⟨by decide,v9.symm ▸ dataFits.2⟩
  obtain ⟨u,keep,stored,u63,ui,uo,heapU⟩:=native_save_and_restore_errata_call_frame.1 R frame (hold+1) [9] v
    floor (by simpa [Nat.add_assoc] using holdFit) v63 one
  refine ⟨u,.seq save keep,u63,?_,ui,uo,?_⟩
  · intro j jb
    have bound : j<2 := jb
    rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
    · simpa [v,NatState.put] using heapU (frame+hold) (Or.inl (by omega))
    · simpa [v9,Nat.add_assoc] using stored 0 (by simp)
  · intro j off
    exact (heapU j (by simp only [List.length_cons,List.length_nil];omega)).trans (unchanged _ (by omega))

private theorem sourceSmall (r : ℕ) (hit : r∈sourceRegs) : r<63 := by simp [sourceRegs] at hit;omega

theorem solution : NativeErrataPublishRawHandle.Spec := by
  constructor
  · intro back R frame hold offset cursor parent rank queue refs ids prior xs a old x s ready
    obtain ⟨floor,fit,current,cLow,cFit,nFit⟩:=ready.limits
    obtain ⟨ptr,atCursor,size⟩:=ready.ready
    obtain ⟨u,save,u63,uData,ui,uo,heapU⟩:=storeSource s floor fit current ptr atCursor size ⟨cFit,nFit⟩
    have raw := ready.project u u63 uData heapU
    obtain ⟨b,v,bb,stage,v63,cursorV,packed,queued,next,vi,vo,heapV⟩:=native_stage_errata_raw_handle.1 R frame offset
      cursor parent rank queue refs ids old x u raw
    have saved : wordsAt v.mem (frame+hold) [cursor,ids.length] := by
      intro i ib
      have nb : i<2 := ib
      have isSlot : frame+hold+i∈[frame+hold,frame+hold+1] := by simp;omega
      exact (heapV _ (by omega) (ready.carry _ isSlot)).trans (uData i ib)
    have fits (j : ℕ) (inList : j∈[cursor,ids.length]) : j<R := by simp at inList;omega
    obtain ⟨w,read,args,w63,wi,wo,heapW⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=hold) (rs:=sourceRegs) (xs:=[cursor,ids.length]) floor fit v63 rfl (by decide)
      sourceSmall fits saved
    have decoded : w.mem 38=cursor ∧ w.mem 39=ids.length := by simpa [sourceRegs] using args
    have same (j : ℕ) (lo : 128 ≤ j) : w.mem j=v.mem j := heapW j (fun mem=>by have := sourceSmall j mem;omega)
    have priorHeap (j : ℕ) (lo : 128 ≤ j) (b : j<frame+hold ∨ frame+hold+2≤j)
        (off : NativeErrataStageRawHandle.Apart frame offset cursor ids.length queue old.length j) : w.mem j=s.mem j :=
      (same j lo).trans ((heapV j lo off).trans (heapU j b))
    have lowQueue := ready.queueLow
    have positive (i j : ℕ) : 128 ≤ slot queue i+j := by unfold slot;omega
    have queuedW : NativeErrataPushChildren.QueueAt queue w (result old x) :=
      fun i y found j jb=>(same _ (positive i j)).trans (queued i y found j jb)
    have packedW : wordsAt w.mem cursor (NativeTagProjection.values refs ids) :=
      fun j jb=>(same _ (by omega)).trans (packed j jb)
    have cursorW := (same _ (by omega : 128 ≤ frame+52)).trans cursorV
    have nextW := (same _ (by omega : 128 ≤ frame+offset+5)).trans next
    obtain ⟨d,emit,d63,rows,posts,offsetD,di,doo,heapD⟩:=native_publish_errata_catalog_at_cursor.1 back R frame
      cursor a prior xs w (ready.publish w w63 decoded.1 decoded.2 cursorW packedW queuedW nextW priorHeap)
    have protectedWord (j : ℕ) (low : 128 ≤ j) (no : Updating frame a prior xs.length j) : d.mem j=w.mem j :=
      heapD _ low no.1 no.2.1 no.2.2
    refine ⟨2+(b+(2+(14*xs.length+15))),d,by omega,.seq save (.seq stage (.seq read emit)),d63,?_,?_,?_,?_,rows,
      posts,offsetD,di.trans (wi.trans (vi.trans ui)),doo.trans (wo.trans (vo.trans uo)),?_⟩
    · exact (protectedWord _ (by omega) (ready.safe _ (Or.inl rfl))).trans cursorW
    · exact (protectedWord _ (by omega) (ready.safe _ (Or.inr (Or.inl rfl)))).trans nextW
    · intro i y seen j jb
      have ib := (List.getElem?_eq_some_iff.mp seen).choose
      have term : j<6 := jb
      have inQueue : queue ≤ slot queue i+j ∧ slot queue i+j < slot queue (result old x).length := by unfold slot;omega
      exact (protectedWord _ (positive i j) (ready.safe _ (Or.inr (Or.inr (Or.inr inQueue))))).trans (queuedW i y seen j jb)
    · intro j jb
      have fit : j < ids.length := by simpa [NativeTagProjection.values] using jb
      exact (protectedWord _ (by omega) (ready.safe _ (Or.inr (Or.inr (Or.inl (by omega)))))).trans (packedW j jb)
    · intro j lo b off no
      exact (protectedWord _ lo no).trans (priorHeap _ lo b off)
  · intro hold offset
    have small (r : ℕ) (h : r∈([9] : List ℕ)) : r<63 := by simp at h;omega
    refine ⟨⟨?_,(native_save_and_restore_errata_call_frame.2.2 (hold+1) [9] small).1⟩,
      native_stage_errata_raw_handle.2 offset,(native_save_and_restore_errata_call_frame.2.2 hold sourceRegs sourceSmall).2,
      native_publish_errata_catalog_at_cursor.2⟩
    dsimp [NativeErrataCallFrame.address,Cmd.room,Expr.need]
    decide
