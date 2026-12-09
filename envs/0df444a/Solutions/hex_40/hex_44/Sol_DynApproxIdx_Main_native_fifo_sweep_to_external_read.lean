-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_sweep_to_external_read
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:24:59.067719+00:00
-- url     : https://prove2.me/submissions/f2d993da-a97b-4def-bdff-72c826270d58

import Theorems.hex_64.hex_b7.Thm_DynApproxIdx_Main_native_fifo_sweep_and_clock
import Theorems.hex_a8.hex_e0.Thm_DynApproxIdx_Main_native_fifo_phase_launch
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
set_option maxHeartbeats 1500000
private theorem runAdd {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) (a b : ℕ) :
    bankRun L ω c (a+b)=bankRun L ω (bankRun L ω c a) b := by
  change (bankStep L ω)^[a+b] c=_
  rw [Nat.add_comm,Function.iterate_add_apply]
  rfl


private theorem blockedStep {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:BankCompleted L c) :bankStep L ω c=c := by
  obtain ⟨⟨i,cmd⟩,inp⟩:=h;simp [bankStep,step,cmd,inp,List.getElem?_map,BankInstr.coreOpcode]
private theorem bankFixed {w : ℕ} (L : BankProgram) (ω : ℕ→BitVec w) (c : BankConfig w)
    (h:bankStep L ω c=c) (n : ℕ) : bankRun L ω c n=c := by
  induction n with
  | zero=> rfl
  | succ n ih=> rw [runAdd,ih];exact h

private theorem finalState {w} (L:BankProgram) (ω:ℕ→BitVec w) (c:BankConfig w) (t:ℕ) (done:BankCompleted L (bankRun L ω c t)) :
    bankComplete L ω c=some (bankRun L ω c t):=by
  classical
  have fin:∃j,BankCompleted L (bankRun L ω c j):=⟨t,done⟩
  have head:=Nat.find_spec fin
  have le:=Nat.find_min' fin done
  obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le le
  unfold bankComplete;rw [dif_pos fin,hd,runAdd L ω c (Nat.find fin) d,bankFixed L ω _ (blockedStep _ _ _ head)]
private theorem atWait (R:Program) (cap slice:ℕ) (L:BankProgram) (loc:Label→ℕ)
    (lk:∀i,i<(block R cap slice loc .waitInput).length → L[loc .waitInput+i]?=(block R cap slice loc .waitInput)[i]?) :
    L[loc .waitInput]?=some (.core (.read 16)):=lk 0 (by change 0<13;decide)
theorem solution (linked : LinkedProgramSpec) (rel : BankRegLinkSpec) (retire : RetirementBankSpec) (clk : PhaseClockSpec)
    (R : Program) (cap slice w : ℕ) (ω : ℕ→BitVec w) (u : BankConfig w) (s : ReplayController) (k : ℕ) (o : Op)
    (m q r : ℕ) (pc : u.cpu.pc=address R cap slice .sweep) (header : NativeClockHeader u s)
    (sp : u.cpu.mem Reg.sweepQuota=BitVec.ofNat w (sweepQuota m q)) (zero : u.cpu.mem Reg.zero=0) (one : u.cpu.mem Reg.one=1)
    (rz : u.cpu.mem (Reg.retireBase+3)=0) (ro : u.cpu.mem (Reg.retireBase+4)=1) (cnt : (bankKeys u s.roles.retired.val).card=m-sweptSlots m q r)
    (min : u.cpu.mem Reg.minimum=BitVec.ofNat w (2^k)) (len : u.cpu.mem Reg.newLength=BitVec.ofNat w (TextScan.nextLength s.textLength o))
    (co : u.cpu.mem (Reg.clockBase+4)=1) (cz : u.cpu.mem (Reg.clockBase+5)=0) (capacity : u.cpu.mem (Reg.clockBase+6)=BitVec.ofNat w cap)
    (seven : u.cpu.mem (Reg.clockBase+13)=BitVec.ofNat w 7) (eight : u.cpu.mem (Reg.clockBase+14)=BitVec.ofNat w 8)
    (mf : m+1<2^(w-1)) (age : 2*(s.age+1)+8<2^(w-1)) (sizeFit : s.baseSize+8<2^(w-1)) (nextSize : max (TextScan.nextLength s.textLength o) (2^k)+8<2^(w-1)) (empty:u.cpu.input=[]) (count:ℕ)
    (openCount:u.cpu.mem Reg.openCount=BitVec.ofNat w count)
    (countFit:2^Nat.clog 2 count<2^(w-1)) (nextFit:2^Nat.clog 2 (max (TextScan.nextLength s.textLength o) (2^k))<2^(w-1)) :
    let L:=program R cap slice;let loc:=address R cap slice;let work:=sweptSlots m q (r+1)-sweptSlots m q r
    let size:=max (TextScan.nextLength s.textLength o) (2^k)
    ∃ a b,a≤6*work+33 ∧ b≤400+R.length+5*(Nat.clog 2 count+Nat.clog 2 size) ∧
      let x:=bankRun L ω u a;let d:=bankRun L ω u (a+b)
      NativeClockHeader x (s.advance k cap o) ∧ (bankKeys x s.roles.retired.val).card=m-sweptSlots m q (r+1) ∧
      x.cells.support.card+work=u.cells.support.card ∧
      d.cpu.pc=loc .waitInput ∧ bankComplete L ω u=some d ∧ BankCompleted L d ∧
      d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos ∧ d.cpu.input=[] ∧
      (∀ j≤a+b,(bankRun L ω u j).cells.support.card≤u.cells.support.card+10) ∧
      (s.switches=false → b=0 ∧ d=x) ∧ (s.switches=true →
        LaunchImage.view d=LaunchImage.result R true (LaunchImage.view x) count size (s.advance k cap o).roles.background (s.advance k cap o).roles.retired) := by

  intro L loc work size
  obtain ⟨a,ma,ep,hdr,_,old,freed,_,frame,inp,out,pos,peak⟩:=
    native_fifo_sweep_and_clock linked rel retire clk R cap slice w ω u s k o m q r pc header sp zero one rz ro cnt min len co cz capacity seven eight mf age sizeFit nextSize
  let x:=bankRun L ω u a
  change NativeClockHeader x (s.advance k cap o) at hdr
  have inpX:x.cpu.input=[]:=inp.trans empty
  have ex:x.cells.support.card+work=u.cells.support.card:=freed
  by_cases sw:s.switches=true
  · have xpc:x.cpu.pc=loc .rotate:=by simpa only [sw,if_true] using ep
    have now:(s.advance k cap o).baseSize=size:=by simp [ReplayController.advance,sw,size]
    have native_fifo_clock_copy:=hdr
    obtain ⟨_,_,_,bg,ret,cur⟩:=hdr
    have cur':x.cpu.mem Reg.scale=BitVec.ofNat w size:=now ▸ cur
    obtain ⟨b,mb,done,ip,ot,cs,view,spc,_,boundary⟩:=
      native_fifo_phase_launch linked R cap slice w ω x true count size _ _ xpc
        ((frame _ (by decide)).trans one) ((frame _ (by decide)).trans zero) cur' bg ret
        ((frame _ (by decide)).trans openCount) (by omega) countFit nextFit
    let d:=bankRun L ω x b
    have both:bankRun L ω u (a+b)=d:=runAdd L ω u a b
    have blocked:BankCompleted L d:=boundary.mpr inpX
    refine ⟨a,b,ma,mb,?_⟩;dsimp only;rw [both]
    refine ⟨?_,old,ex,done,both ▸ finalState L ω u (a+b) (both ▸ blocked),blocked,ot.trans out,cs.trans pos,ip.trans inpX,?_,by simp [sw],fun _=>view⟩
    · exact (native_fifo_clock_copy : NativeClockHeader x (s.advance k cap o))
    · intro j hj;by_cases before:j≤a
      · exact (peak j before).trans (by omega)
      · have rest:=spc (j-a) (by omega)
        rw [show j=a+(j-a) by omega,runAdd];exact rest.trans (by omega)
  · have notSwitch:s.switches=false:=Bool.eq_false_iff.mpr sw
    have endpoint:x.cpu.pc=loc .waitInput:=by simpa only [notSwitch,Bool.false_eq_true,if_false] using ep
    have opcode:=atWait R cap slice L loc ((linked R cap slice).2 .waitInput)
    have blocked:BankCompleted L x:=⟨⟨16,endpoint ▸ opcode⟩,inpX⟩
    refine ⟨a,0,ma,Nat.zero_le _,?_⟩;dsimp only;rw [Nat.add_zero]
    exact ⟨hdr,old,ex,endpoint,finalState L ω u a blocked,blocked,out,pos,inpX,fun j hj=>(peak j hj).trans (by omega),fun _=>⟨rfl,rfl⟩,fun h=>(sw h).elim⟩
