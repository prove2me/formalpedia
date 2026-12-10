-- Prove2me | solution 1 for DynApproxIdx.Main.native_sample_both_serialized_parent_windows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:31:22.384127+00:00
-- url     : https://prove2.me/submissions/83c09d75-109b-44ff-b2e7-f7e25595ccfb

import Definitions.hex_de.hex_db.Def_DynApproxIdx_Main_NativePermanentPatchSidePair
import Theorems.hex_bb.hex_19.Thm_DynApproxIdx_Main_native_sample_serialized_parent_window
import Theorems.hex_17.hex_dc.Thm_DynApproxIdx_Main_native_compose_query_side_visits
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativePermanentSideArguments NativePatchWindowLoad NativePermanentPatchSidePair
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem splitTime {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n m : ℕ) :
    run P ω c (n+m)=run P ω (run P ω c n) m := by
  rw [Nat.add_comm n m,run,Function.iterate_add_apply];rfl
private def Progress {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n slack : ℕ) :=
  (∀j<n,¬IsCompleted P (run P ω s j)) ∧ ∀j ≤ n,usedCells (run P ω s j) ≤ usedCells s+↑n+↑slack

private theorem join {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n m x y : ℕ)
    (a : Progress P ω s n x) (b : Progress P ω (run P ω s n) m y) :
    Progress P ω s (n+m) (x+y) := by
  refine ⟨?_,?_⟩
  · intro j hj
    by_cases small:j<n
    · exact a.1 _ small
    rw [show j=n+(j-n) by omega,splitTime]
    exact b.1 _ (by omega)
  · intro j hj
    by_cases small:j ≤ n
    · have h1 : (↑n:ℕ∞) ≤ ↑(n+m) := by exact_mod_cast (show n ≤ n+m by omega)
      have h2 : (↑x:ℕ∞) ≤ ↑(x+y) := by exact_mod_cast (show x ≤ x+y by omega)
      exact (a.2 _ small).trans (add_le_add (add_le_add le_rfl h1) h2)
    rw [show j=n+(j-n) by omega,splitTime]
    calc
      _ ≤ usedCells (run P ω s n)+↑m+↑y := b.2 _ (by omega)
      _ ≤ usedCells s+↑n+↑x+↑m+↑y := add_le_add (add_le_add (a.2 _ le_rfl) le_rfl) le_rfl
      _ = _ := by push_cast;abel

private theorem sideLength (pc : ℕ) : pc+(NativeReadSideBatch.code pc).length=NativeReadSideBatch.endAt pc := by
  rw [NativeReadSideBatch.code,List.length_append,List.length_append,List.length_append,blen,
    NativeMaterializedQuerySide.code,List.length_append,blen,TemporarySideJournal.lookupCode,List.length_append,blen]
  change _+(4+(TemporarySideJournal.route.emit.size+12+NativeMaterializedQuerySide.save.emit.size)+NativeReadSideBatch.advance.emit.size+1)=_
  unfold NativeReadSideBatch.endAt NativeReadSideBatch.afterAdvance NativeReadSideBatch.afterLookup NativeReadSideBatch.oneAt NativeMaterializedQuerySide.lookupEnd
  omega

private theorem fullLength (pc : ℕ) (x : Window) : pc+(NativePermanentPatchSides.code pc x).length=NativePermanentPatchSides.endAt pc x := by
  rw [NativePermanentPatchSides.code,NativePermanentSidePackets.code,List.length_append,List.length_append,blen,blen]
  have h:=sideLength (NativePermanentSidePackets.scanAt (NativePermanentPatchSides.scanAt pc x))
  change _=NativePermanentPatchSides.endAt pc x at h
  unfold NativePermanentSidePackets.scanAt NativePermanentPatchSides.scanAt at h ⊢
  omega

private theorem protect (W : Workspace) (x y lx ly : List ℕ) (i : ℕ) :
    Protected W (x++y) (lx++ly) i → Protected W x lx i ∧ Protected W y ly i := by
  rintro ⟨buffer,work,log,pair⟩
  simp only [List.length_append] at buffer log
  exact ⟨⟨buffer.imp id (fun h=>by omega),fun j hj=>work j (List.mem_append_left _ hj),log.imp id (fun h=>by omega),fun h=>pair (List.mem_append_left _ h)⟩,
    ⟨buffer.imp id (fun h=>by omega),fun j hj=>work j (List.mem_append_right _ hj),log.imp id (fun h=>by omega),fun h=>pair (List.mem_append_right _ h)⟩⟩

theorem solution : NativePermanentPatchSidePair.Spec := by
  intro σ w N base U srcOld srcNew pc old fresh W cache P ω c ready continuation fit here entry p trace
  let empty:=NativePermanentSidePackets.emptyCache
  let trace0:=visit p empty ω old cache c.coinPos
  let trace1:=visit p empty ω fresh trace0.cache trace0.coins
  have atNew := afterAt (A:=NativePermanentPatchSides.code pc .old) (B:=NativePermanentPatchSides.code (newAt pc) .new) here
  rw [fullLength] at atNew
  obtain ⟨n,nt,point,coins0,bits0,empty0,found0,_,_,ui,uo,frame0,live0,peak0⟩:=native_sample_serialized_parent_window σ w N base U srcOld pc .old old W cache P ω c
    ready (leftAt here) entry
  let u:=run P ω c n
  have firstFrame (i : ℕ) (hi:128 ≤ i) (h:Protected W old trace0.log i) : u.mem i=c.mem i := frame0 i hi h.1 h.2.1 h.2.2.1 h.2.2.2
  have next := continuation u coins0 bits0 empty0 firstFrame
  obtain ⟨m,mt,finish,coins1,bits1,empty1,found1,_,_,di,doo,frame1,live1,peak1⟩:=native_sample_serialized_parent_window σ w N base U srcNew (newAt pc) .new fresh W trace0.cache P ω u
    next atNew point
  have coinOld : u.coinPos=trace0.coins := coins0
  rw [coinOld] at coins1 bits1 found1 frame1
  have composition : trace=⟨trace1.cache,trace1.coins,trace0.log++trace1.log⟩ :=
    (native_compose_query_side_visits w p empty cache ω c.coinPos old).1 fresh
  have updated (i : ℕ) (h:i∈old++fresh) : ∃b,trace1.cache i=some b := by
    rcases List.mem_append.mp h with old_ | fresh_
    · obtain ⟨b,prior,_⟩:=found0 i old_
      have keep := (native_compose_query_side_visits w p empty trace0.cache ω trace0.coins fresh).2.1 i b
        (by simpa [empty,NativePermanentSidePackets.emptyCache] using prior)
      exact ⟨b,by simpa [empty,NativePermanentSidePackets.emptyCache] using keep⟩
    · obtain ⟨b,value,_⟩:=found1 i fresh_
      exact ⟨b,value⟩
  have prog := join P ω c n m (7*old.length) (7*fresh.length) ⟨live0,peak0⟩ ⟨live1,peak1⟩
  refine ⟨n+m,by omega,?_⟩
  dsimp only
  rw [splitTime P ω c n m]
  rw [composition]
  refine ⟨finish,coins1,bits1,empty1,?_,di.trans ui,doo.trans uo,?_,prog.1,by simpa only [Nat.mul_add] using prog.2⟩
  · intro i hi
    obtain ⟨b,hb⟩:=updated i hi
    have h := bits1 i (fit i hi)
    change cell _ _ _ (trace1.cache i) at h
    rw [hb] at h
    exact ⟨b,hb,h.2⟩
  · intro i h frame
    obtain ⟨x,y⟩:=protect W old fresh trace0.log trace1.log i frame
    exact (frame1 i h y.1 y.2.1 y.2.2.1 y.2.2.2).trans (firstFrame i h x)
