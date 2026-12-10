-- Prove2me | solution 1 for DynApproxIdx.Main.native_execute_sampled_substring_half_level
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:11:19.546059+00:00
-- url     : https://prove2.me/submissions/2f42c94c-37c2-47e6-9c64-7d60e43c4598
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_35.hex_85.Def_DynApproxIdx_Main_NativeRunSampledLayer
import Theorems.hex_13.hex_d5.Thm_DynApproxIdx_Main_native_prepare_sampled_substring_layer
import Theorems.hex_67.hex_54.Thm_DynApproxIdx_Main_native_dispatch_sampled_substring_fringe
import Theorems.hex_c6.hex_39.Thm_DynApproxIdx_Main_native_agree_on_sampled_half_fringe
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringArmExecution NativeSubstringJobPair NativeSubstringCompression NativeNumericFormation NativeNumericBatch
open NativeFringeLayerController NativeHalfFringeDispatch NativeJointFringePartition NativeRealizeArmPartition SubstringFringeView
open NativeSubstringLayerSplit NativeHalfFringeViewAgreement NativeRunSampledLayer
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

private theorem coordWords (name : ParseSymbol→ℕ) (j : Tasks) (op : FragmentPass) :
    1 < (j.words name).length ∧ (j.words name)[1]! =(j.view op).first ∧
      2 < (j.words name).length ∧ (j.words name)[2]! =(j.view op).stop := by
  cases j <;> simp [Tasks.words,Tasks.view,Arm.words]

theorem solution : NativeRunSampledLayer.Spec := by
  intro σ w pc j S C h P ω s ready here entry
  obtain ⟨setup,wide,jobmatch,room,x,y,agree,coordFrame,fits,dispatch⟩:=ready
  have mode : j.step=.half S := setup.1
  have qLow : 128 ≤ j.q := setup.2.2.1
  have outLow : 128 ≤ j.out := by have h:=setup.2.2.2.1;omega
  obtain ⟨n,nt,point,setUp,op1,pk1⟩:=native_prepare_sampled_substring_layer σ w pc j S C h P ω s setup wide (leftAt here) entry
  let u:=run P ω s n
  have coin : u.coinPos=s.coinPos := (pk1 n le_rfl).1
  have atDispatch : At P (NativePrepareSampledLayer.endAt pc) (NativeHalfFringeDispatch.code (NativePrepareSampledLayer.endAt pc)) := by
    have after:=afterAt (A:=NativePrepareSampledLayer.program.emit.code pc) (B:=NativeHalfFringeDispatch.code (NativePrepareSampledLayer.endAt pc)) here
    rw [blen] at after
    exact after
  have arg := dispatch u setUp
  have md : j.work.first.job.mode=.pairs := arg.1
  obtain ⟨image,agreeView,growth,tokens,ordinal,endBound,_,_,_,_,ui,uo,keep⟩:=setUp
  have pureView : j.jobs.view (.half S)=j.next := by simpa only [mode] using agreeView
  have viewEq : (compiledView C j.work ω s.coinPos).2=j.next :=
    (native_agree_on_sampled_half_fringe w C j.work j.jobs S ω s.coinPos jobmatch md room
      (x.trans (congrArg View.first pureView).symm) (y.trans (congrArg View.stop pureView).symm) agree).trans pureView
  have viewU : (compiledView C j.work ω u.coinPos).2=j.next := by rw [coin];exact viewEq
  have result:=native_dispatch_sampled_substring_fringe σ w (NativePrepareSampledLayer.endAt pc) C j.work P ω u arg atDispatch point
  dsimp only at result
  obtain ⟨m,words,g,L,t,left,right,mt,wt,finish,link,outs,widths,ln,coins,per,tmp,new60,log,q23,q63,di,doo,frame,op2,pk2⟩:=
    result (by simpa only [viewU] using fits)
  rw [viewU] at mt outs
  rw [coin] at outs ln coins tmp new60 log frame
  let d:=run P ω u m
  have stable (i : ℕ) (h:i=j.out+1 ∨ i=j.out+2) : d.mem i=u.mem i := by
    obtain ⟨heap,dst,header,side,journal,nolog,width⟩:=coordFrame i h
    exact frame i (by rcases h with rfl|rfl <;> omega)
      (heap.imp id (fun hi=>by omega)) dst header side journal nolog (width.imp id (fun hi=>by omega))
  obtain ⟨in1,word1,in2,word2⟩:=coordWords j.name j.jobs j.step
  have c1 : (d.mem (j.out+1)).toNat=j.next.first :=
    (congrArg BitVec.toNat (stable _ (.inl rfl))).trans ((image _ in1).trans (word1.trans (congrArg View.first agreeView)))
  have c2 : (d.mem (j.out+2)).toNat=j.next.stop :=
    (congrArg BitVec.toNat (stable _ (.inr rfl))).trans ((image _ in2).trans (word2.trans (congrArg View.stop agreeView)))
  have stay (i : ℕ) (small:i<64) (free:i∉NativePrepareSampledLayer.changed) : u.mem i=s.mem i :=
    keep i (.inl small) free (.inl (by omega)) (.inl (by omega))
  have keep23 : u.mem 23=s.mem 23 := stay 23 (by decide) (by decide)
  have keep63 : u.mem 63=s.mem 63 := stay 63 (by decide) (by decide)
  have ct : n+m ≤ NativeRunSampledLayer.budget j := by unfold NativeRunSampledLayer.budget;omega
  have p1 : Progress P ω s n 0 := ⟨op1,fun i hi=>by simpa using (pk1 i hi).2⟩
  have p2 : Progress P ω u m (7*Work.total j.work) := ⟨op2,pk2⟩
  have progress:=join P ω s n m 0 (7*Work.total j.work) p1 p2
  refine ⟨n+m,words,g,L,t,left,right,ct,wt,?_⟩
  dsimp only
  rw [splitTime P ω s n m]
  refine ⟨finish,link,outs,widths,ln,growth,tokens,ordinal,endBound,coins,per,tmp,new60,log,c1,c2,
    q23.trans keep23,q63.trans keep63,di.trans ui,doo.trans uo,?_,progress.1,by simpa using progress.2⟩
  intro i low sq so hp dst header side journal nolog width
  exact (frame i low hp dst header side journal nolog width).trans
    (keep i (.inr low) (by simp [NativePrepareSampledLayer.changed,NativeFragmentSplit.scratch,NativeFragmentEndpoint.scratch,NativeContextRead.scratch,NativeFringeCacheArguments.changed];omega) sq so)
