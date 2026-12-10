-- Prove2me | solution 1 for DynApproxIdx.Main.native_step_mixed_substring_directory
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:18:35.451297+00:00
-- url     : https://prove2.me/submissions/9d071c7a-705b-4e34-9f1b-a448da205ecd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_63.hex_ff.Def_DynApproxIdx_Main_NativeMixedFringeStep
import Theorems.hex_14.hex_49.Thm_DynApproxIdx_Main_native_control_substring_directory_cursor
import Theorems.hex_ba.hex_fa.Thm_DynApproxIdx_Main_native_select_and_prepare_substring_pass
import Theorems.hex_1e.hex_51.Thm_DynApproxIdx_Main_native_layout_mixed_substring_directory
import Theorems.hex_cf.hex_13.Thm_DynApproxIdx_Main_native_execute_mixed_substring_level
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeFringeLayerController NativeHalfFringeDispatch
open NativeMixedFringeDirectory NativeMixedFringeStep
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

private theorem joinedCoin {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n m : ℕ)
    (a : ∀i ≤ n, (run P ω s i).coinPos=s.coinPos)
    (b : ∀i ≤ m, (run P ω (run P ω s n) i).coinPos=(run P ω s n).coinPos) :
    ∀i ≤ n+m,(run P ω s i).coinPos=s.coinPos := by
  intro i hi
  by_cases first:i ≤ n
  · exact a i first
  rw [show i=n+(i-n) by omega,splitTime]
  exact (b _ (by omega)).trans (a n le_rfl)

theorem solution : NativeMixedFringeStep.Spec := by
  intro σ w pc p C a j Q S P ω s ok here entry
  obtain ⟨guard,phase,output,wLarge,phaseWide,advanceWide,args⟩:=ok
  have pNext : p+12 ≤ C.stop := phase.2.1.2.2.1
  have rowBelow : 128 ≤ p := by have a:=phase.2.1.2.1;have b:=phase.2.1.1;omega
  have outLow : 128 ≤ C.out := phase.2.1.2.2.2.2.1
  have xlow : 128 ≤ C.header := guard.1
  obtain ⟨guardCode,phaseCode,_,_,_,advanceCode,_⟩:=native_layout_mixed_substring_directory pc P here
  obtain ⟨g,gt,gpc,gframe,gin,gout,gopen,gpeak⟩:=native_control_substring_directory_cursor.1 σ w pc (selectAt pc) (exitAt pc) p C.stop C.header P ω s
    guard.1 guard.2.1 guard.2.2.1 guard.2.2.2.1 guard.2.2.2.2.1 guard.2.2.2.2.2.1 guard.2.2.2.2.2.2.1
    guard.2.2.2.2.2.2.2.1 guard.2.2.2.2.2.2.2.2 guardCode entry
  let r:=run P ω s g
  have stage1 : r.pc=selectAt pc := gpc.trans (if_pos (by omega))
  have high (i : ℕ) (hi:128 ≤ i) : (observe r).mem i=(observe s).mem i :=
    congrArg BitVec.toNat (gframe i (.inr hi) (by omega) (by omega))
  have r23 : (observe r).mem 23=(observe s).mem 23 := congrArg BitVec.toNat (gframe 23 (.inl (by decide)) (by decide) (by decide))
  have r63 : (observe r).mem 63=(observe s).mem 63 := congrArg BitVec.toNat (gframe 63 (.inl (by decide)) (by decide) (by decide))
  have readyPhase : NativeFringePhaseRow.Ready (cap σ) C p a j (observe r) := by
    obtain ⟨⟨⟨c23,c63,cs,co⟩,cntL,cntR,hx,hy⟩,bounds,row,fit,lp,rp,lf,rf,nl,nr,xf,yf⟩:=phase
    have H (i : ℕ) : (observe r).mem (C.header+i)=(observe s).mem (C.header+i) := high _ (by omega)
    exact ⟨⟨⟨r23.trans c23,r63.trans c63,(H 11).trans cs,(H 12).trans co⟩,(H 10).trans cntL,(H 8).trans cntR,
      (high _ (by omega)).trans hx,(high _ (by omega)).trans hy⟩,bounds,fun i hi=>(high _ (by omega)).trans (row i hi),
      fit,(H 9).trans lp,(H 7).trans rp,lf,rf,nl,nr,xf,yf⟩
  obtain ⟨n,nt,npc,prepared,nframe,nin,nout,nopen,npeak⟩:=native_select_and_prepare_substring_pass σ w (selectAt pc) (halfAt pc) (runAt pc) p C a j P ω r
    wLarge readyPhase phaseWide phaseCode stage1
  let u:=run P ω r n
  have af : AfterSelect C s u := by
    intro i outside a b c e nr h1 h5 h6 gap
    exact (BitVec.eq_of_toNat_eq (nframe i outside a b c nr h1 h5 h6 gap)).trans (gframe i outside a e)
  have coin : u.coinPos=s.coinPos := (npeak n le_rfl).1.trans (gpeak g le_rfl).1
  obtain ⟨bodyReady,restart⟩:=args u prepared af coin
  obtain ⟨m,words,z,L,t,left,right,mt,mpc,body,open_,peak⟩:=native_execute_mixed_substring_level σ w pc a j Q C.header S P ω u bodyReady here npc
  let v:=run P ω u m
  let f:=NativeMixedFringeBody.invocation a j Q ω u.coinPos
  have original := body
  obtain ⟨wt,outs,widths,ln,physMatch,x,y,tokens,growth,ordinal,stop,v23,v63,vin,vout,journal,frame⟩:=body
  obtain ⟨header,safe⟩:=restart
  change f.header=C.header at header
  change L.length ≤ f.vocab.length+Work.total j.work at ln
  have memH (off : ℕ) (hf:off=11 ∨ off=12) : v.mem (C.header+off)=s.mem (C.header+off) := by
    let i:=C.header+off
    obtain ⟨scratch,out,heap,dst,wb,rest⟩:=safe i (by rcases hf with rfl|rfl;exact .inl rfl;exact .inr rfl)
    change (i < f.job.top ∨ f.job.top+j.work.space ≤ i) at heap
    have hp : i < f.job.top ∨ f.job.top+words ≤ i := heap.imp id (fun h=>by omega)
    have hd : i < f.header+3 ∨ f.header+11 ≤ i := .inr (by rcases hf with rfl|rfl <;> omega)
    change (i < Q.wb ∨ Q.wb+f.vocab.length+Work.total j.work ≤ i) at wb
    have ww : i < Q.wb ∨ Q.wb+L.length ≤ i := wb.imp id (fun h=>by omega)
    have inS : u.mem i=s.mem i := af i (.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
      (by simp [NativeFringeDirectory.changed,NativeFringeDirectory.loads];omega) (by omega) (by omega) (by omega) (.inl (by rcases hf with rfl|rfl <;> omega))
    exact (frame i (by omega) scratch out hp dst hd ww rest).trans inS
  have q23 : (v.mem 23).toNat=p := (congrArg BitVec.toNat v23).trans prepared.1.1
  have q63 : (v.mem 63).toNat=C.header := (congrArg BitVec.toNat v63).trans prepared.1.2.1
  have restartFit : p+12 < cap σ := by have h:=guard.2.2.1;omega
  obtain ⟨k,kt,kpc,k23,kframe,kin,kout,kopen,kpeak⟩:=native_control_substring_directory_cursor.2 σ w (advanceAt pc) pc p P ω v
    restartFit q23 advanceWide advanceCode mpc
  let d:=run P ω v k
  have fields (i : ℕ) (hi:128 ≤ i) : (observe d).mem i=(observe v).mem i := congrArg BitVec.toNat (kframe i (.inr hi) (by omega))
  obtain ⟨_,_,_,_,_,_,_,lCount,_,rCount,_⟩:=outs
  change z.mem (f.header+10)=j.next.left.length at lCount
  change z.mem (f.header+8)=j.next.right.length at rCount
  have countL : (observe d).mem (C.header+10)=j.next.left.length :=
    (fields _ (by omega)).trans ((physMatch _ (by omega)).trans (by simpa only [header] using lCount))
  have countR : (observe d).mem (C.header+8)=j.next.right.length :=
    (fields _ (by omega)).trans ((physMatch _ (by omega)).trans (by simpa only [header] using rCount))
  have cur : NativeFringeDirectoryWalk.Cursor C (p+12) (observe d) :=
    ⟨k23,(congrArg BitVec.toNat (kframe 63 (.inl (by decide)) (by decide))).trans q63,
      (fields _ (by omega)).trans ((congrArg BitVec.toNat (memH 11 (.inl rfl))).trans guard.2.2.2.2.2.2.2.1),
      (fields _ (by omega)).trans ((congrArg BitVec.toNat (memH 12 (.inr rfl))).trans phase.1.1.2.2.2)⟩
  have coords : (observe d).mem (C.out+1)=j.next.first ∧ (observe d).mem (C.out+2)=j.next.stop := by
    rw [output];exact ⟨(fields _ (by omega)).trans x,(fields _ (by omega)).trans y⟩
  have p1 : Progress P ω s g 0 := ⟨gopen,fun i hi=>by simpa using (gpeak i hi).2⟩
  have p2 : Progress P ω r n 0 := ⟨nopen,fun i hi=>by simpa using (npeak i hi).2⟩
  have p3 : Progress P ω u m (NativeMixedFringeBody.allowance a j) := ⟨open_,peak⟩
  have p4 : Progress P ω v k 0 := ⟨kopen,fun i hi=>by simpa using (kpeak i hi).2⟩
  have p23 := join P ω r n m 0 (NativeMixedFringeBody.allowance a j) p2 p3
  have p234 := join P ω r (n+m) k (0+NativeMixedFringeBody.allowance a j) 0 p23 (by rw [splitTime];exact p4)
  have full := join P ω s g (n+m+k) 0 (0+NativeMixedFringeBody.allowance a j+0) p1 p234
  refine ⟨g+(n+m+k),words,u,v,z,L,t,left,right,by unfold costBound;omega,?_⟩
  dsimp only
  rw [splitTime P ω s g (n+m+k),splitTime P ω r (n+m) k,splitTime P ω r n m]
  exact ⟨kpc,⟨cur,countL,countR,coords⟩,af,coin,original,kframe,(kpeak k le_rfl).1,kin.trans (vin.trans (nin.trans gin)),
    kout.trans (vout.trans (nout.trans gout)),full.1,by simpa using full.2⟩
