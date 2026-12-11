-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_edit_directory_with_dictionary_origin
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T12:49:04.085717+00:00
-- url     : https://prove2.me/submissions/a4f77dbf-f535-4b35-8b1d-644178541372

import Definitions.hex_5d.hex_17.Def_DynApproxIdx_Main_NativeRunEditDirectoryOrigin
import Theorems.hex_88.hex_0d.Thm_DynApproxIdx_Main_native_select_current_edit_pass
import Theorems.hex_d6.hex_a7.Thm_DynApproxIdx_Main_native_layout_fixed_scale_edit_directory
import Theorems.hex_82.hex_2b.Thm_DynApproxIdx_Main_native_step_edit_directory_with_dictionary_origin
import Theorems.hex_22.hex_98.Thm_DynApproxIdx_Main_native_identify_measured_edit_layer
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal FixedScaleController DirectoryParseRepair NativeExecuteEditLayer
open NativePermanentSideArguments NativeLazyParseSide NativeEditDirectoryStep NativeRunEditDirectory MeasuredParseEndpoints
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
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

theorem solution : NativeRunEditDirectoryOrigin.Spec := by
  intro w K finish layers edit j x y s time slack app schedule here entry
  dsimp only
  induction schedule with
  | @done edit x y s r guard runEnd =>
    obtain ⟨w0,dLo,dHi,jFit,hFit,jCap,hCap,dir,lim,idx,read,wd0,wd1⟩:=guard
    have select := (native_layout_fixed_scale_edit_directory K.pc K.P here).1
    obtain ⟨n,nt,point,frame,di,doo,alive,peak⟩:=native_select_current_edit_pass K.σ w K.pc (NativeEditDirectoryWalk.halfAt K.pc)
      (NativeEditDirectoryWalk.runsAt K.pc) (NativeEditDirectoryWalk.exitAt K.pc) K.D K.H K.H r K.P K.ω s
      w0 dLo dHi jFit hFit jCap hCap dir lim idx read wd0 wd1 select entry
    let d:=run K.P K.ω s n
    have place : d.pc=NativeEditDirectoryWalk.exitAt K.pc := by simpa [NativeSelectEditPass.destination] using point
    have finishAt : finish edit d := runEnd d ⟨frame,(peak n le_rfl).1,di,doo⟩
    have pass : (d.mem passCell).toNat=K.H := (congrArg BitVec.toNat (frame _ (by decide))).trans idx
    exact ⟨n,by simpa using nt,place,pass,finishAt,app,by simp [LocalParseSplice.update],by simp [LocalParseSplice.update],di,doo,alive,
      fun i hi=>by simpa using (peak i hi).2⟩
  | @more t layers edit j x y s time slack N base p W cache opj depth address align symbols tc ready next ih =>
    obtain ⟨scan,m,wo,wn,words,root,so,sn,L',L'',u,v,start,beforeCommit,commitOut,done,st,sCoin,frame,result,memory,dictionary,back,di,doo,live,peak⟩:=
      native_step_edit_directory_with_dictionary_origin K.σ w N base K.pc p W cache K.P K.ω s ready here entry
    let n:=scan+m+1
    let q:=run K.P K.ω s n
    let b:=p.relay so sn L' L''
    have effect : NativeRunEditDirectoryOrigin.Effect K N p W cache s q := ⟨scan,m,wo,wn,words,root,so,sn,L',L'',u,v,start,beforeCommit,commitOut,done,st,sCoin,frame,result,memory,dictionary,back⟩
    have qpc : q.pc=K.pc := congrArg Config.pc back
    obtain ⟨patchEq,rowEq,meaning⟩:=native_identify_measured_edit_layer p edit align
    obtain ⟨oldLen,newLen,app'⟩:=meaning x y app symbols
    obtain ⟨k,kt,pc2,lim,finish2,apply2,old2,new2,i2,o2,open2,peak2⟩:=ih q effect app' qpc
    have cost : n ≤ charge p := by
      have h := result.1
      change m ≤ (NativeAdvanceEditPatchHeader.selectBank.emit.size+2)*2+p.parentBudget+NativeFinishEditPatch.budget p.current (p.relay 0 0 [] []) at h
      unfold charge n
      omega
    have sl : 7*(b.oldIDs.length+b.newIDs.length)=allowance p := rfl
    have p1 : Progress K.P K.ω s n (allowance p) := ⟨live,peak⟩
    have p2 : Progress K.P K.ω q k slack := ⟨open2,peak2⟩
    have prog:=join K.P K.ω s n k (allowance p) slack p1 p2
    have lifted : (LocalParseSplice.levelStep p.op t edit).2=p.patch := by rw [tc];exact patchEq.symm
    have outEq : (LocalParseSplice.update ((p.op,t)::layers) edit).2=(LocalParseSplice.update layers p.patch).2 := by
      simp only [LocalParseSplice.update,lifted]
    have carry : ∀u : Tokens,IndexedFragmentKeys.topLayer u (((p.op,t)::layers).map Prod.fst)=
        IndexedFragmentKeys.topLayer (p.op.apply u) (layers.map Prod.fst) := fun _=>rfl
    refine ⟨n+k,by omega,?_⟩
    rw [splitTime K.P K.ω s n k,outEq,carry x,carry y]
    refine ⟨pc2,lim,finish2,apply2,?_,?_,i2.trans di,o2.trans doo,prog.1,prog.2⟩
    · simp only [List.length_cons];omega
    · simp only [List.length_cons];omega
