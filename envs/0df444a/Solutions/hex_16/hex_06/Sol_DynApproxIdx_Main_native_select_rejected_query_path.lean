-- Prove2me | solution 1 for DynApproxIdx.Main.native_select_rejected_query_path
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:50:02.310999+00:00
-- url     : https://prove2.me/submissions/b058b5af-e966-4e63-987d-daf1c6863e15

import Definitions.hex_6f.hex_87.Def_DynApproxIdx_Main_NativeFallbackGate
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFallbackGate DynApproxIdx.Main.RangeTree.RAM
set_option maxHeartbeats 1500000

private theorem lengthCode (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc <;> simp [Block.code,Block.size, *] <;> omega

private theorem consecutive {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl

private theorem stepOne {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (i : ℕ) :
    run P η s (i+1)=step P η (run P η s i) := by
  rw [consecutive]
  rfl

private theorem used_assign {w : ℕ} (u : Config w) (i : ℕ) (v : BitVec w) :
    usedCells (u.assign i v) ≤ usedCells u+1 := by
  have sub : {j | (u.assign i v).mem j≠0} ⊆ {j | u.mem j≠0} ∪ {i} := by
    intro j h
    by_cases same : j=i
    · exact Or.inr same
    · exact Or.inl (by simpa [Config.assign,Function.update_of_ne same] using h)
  calc
    usedCells (u.assign i v) ≤ ({j | u.mem j≠0} ∪ {i}).encard := Set.encard_le_encard sub
    _ ≤ usedCells u+1 := by simpa [usedCells] using Set.encard_union_le {j | u.mem j≠0} {i}

private theorem branchTest {w : ℕ} (pos : 0<w) (flag : Bool) :
    ((0 : BitVec w)-BitVec.ofNat w (if flag then 1 else 0)).msb=flag := by
  cases flag with
  | false => simp
  | true =>
    change ((0 : BitVec w)-1).msb=true
    rw [zero_sub]
    change (-1#w).msb=true
    rw [BitVec.neg_one_eq_allOnes,BitVec.msb_allOnes pos]

private theorem branchRun {w : ℕ} (η : ℕ→BitVec w) (R : Program) (c : Config w) (pc rejected : ℕ) (flag : Bool)
    (pos : 0<w) (entry : c.pc=pc) (valid : At R pc (branchCode rejected))
    (tag : c.mem 7=BitVec.ofNat w (if flag then 1 else 0)) :
    let d:=run R η c 3
    d.pc=(if flag then rejected else pc+3) ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀j,j≠8 → d.mem j=c.mem j) ∧ (∀j<3,¬IsCompleted R (run R η c j)) ∧
    ∀j≤3,(run R η c j).coinPos=c.coinPos ∧ usedCells (run R η c j)≤usedCells c+2 := by
  have code0 : R[pc]?=some (.sub 8 8 8) := by simpa [branchCode] using valid 0 (by change 0<3;decide)
  have code1 : R[pc+1]?=some (.sub 8 8 7) := by simpa [branchCode] using valid 1 (by change 1<3;decide)
  have code2 : R[pc+2]?=some (.bltz 8 rejected) := by simpa [branchCode] using valid 2 (by simp [branchCode])
  let a:=c.assign 8 0
  let b:=a.assign 8 ((0 : BitVec w)-c.mem 7)
  let d:={b with pc:=if flag then rejected else pc+3}
  have first : run R η c 1=a := by
    rw [show (1:ℕ)=0+1 by decide,stepOne]
    simp [run,step,entry,code0,a]
  have next : run R η c 2=b := by
    rw [show (2:ℕ)=1+1 by decide,stepOne,first]
    simp [step,a,b,Config.assign,entry,code1]
  have leave : run R η c 3=d := by
    rw [show (3:ℕ)=2+1 by decide,stepOne,next]
    have bpc : b.pc=pc+2 := by simp [a,b,Config.assign,entry,Nat.add_assoc]
    have jumping : (b.mem 8).msb=flag := by
      simpa [b,Config.assign,tag] using branchTest pos flag
    simp only [step,bpc,code2,jumping]
    cases flag <;> simp [d,Nat.add_assoc]
  have aCost := used_assign c 8 0
  have bCost := used_assign a 8 ((0 : BitVec w)-c.mem 7)
  have aPeak : usedCells a ≤ usedCells c+1 := aCost
  have bPeak : usedCells b ≤ usedCells c+2 := by
    have eq : ((1 : ℕ∞)+1)=2 := rfl
    exact (show usedCells b≤usedCells a+1 from bCost).trans (by simpa only [add_assoc,eq] using add_le_add_left aPeak (1 : ℕ∞))
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [leave]
  · rw [leave];rfl
  · rw [leave];rfl
  · intro j keep
    rw [leave]
    simp [d,b,a,Config.assign,Function.update_of_ne keep]
  · intro j fit
    interval_cases j
    · rintro ⟨⟨i,atRead⟩,_⟩
      change R[c.pc]?=some (.read i) at atRead
      rw [entry,code0] at atRead
      exact Instr.noConfusion (Option.some.inj atRead)
    · rw [first]
      rintro ⟨⟨i,atRead⟩,_⟩
      have apc : a.pc=pc+1 := by simp [a,Config.assign,entry]
      rw [apc,code1] at atRead
      exact Instr.noConfusion (Option.some.inj atRead)
    · rw [next]
      rintro ⟨⟨i,atRead⟩,_⟩
      have bpc : b.pc=pc+2 := by simp [a,b,Config.assign,entry,Nat.add_assoc]
      rw [bpc,code2] at atRead
      exact Instr.noConfusion (Option.some.inj atRead)
  · intro j fit
    interval_cases j
    · exact ⟨rfl,le_self_add⟩
    · rw [first]
      exact ⟨rfl,aPeak.trans (by gcongr;decide)⟩
    · rw [next]
      exact ⟨rfl,bPeak⟩
    · rw [leave]
      exact ⟨rfl,bPeak⟩

theorem solution : NativeFallbackGate.Spec := by
  intro σ w addr entry rejected flag R η c s addrLo addrFit width wide here full source digit
  let cmd:=loadFlag addr
  let u:=s.put 7 (if flag then 1 else 0)
  have atAddr : (Expr.load (.lit addr)).eval s.mem=(if flag then 1 else 0) := digit
  have checked : (Expr.load (.lit addr)).small (cap σ) s.mem := by
    refine ⟨addrFit,Or.inr addrLo,?_⟩
    change s.mem addr<cap σ
    rw [digit]
    split <;> omega
  have eval : BEval (cap σ) cmd s 1 u := by
    change BEval (cap σ) (.set 7 (.load (.lit addr))) s 1 (s.put 7 (if flag then 1 else 0))
    rw [←atAddr]
    exact .set checked
  have room : cmd.room := by dsimp [cmd,loadFlag,Cmd.room,Expr.need];decide
  have left : At R entry (cmd.emit.code entry) := by
    intro j jb
    have rhs:=full j (by unfold code;change j<((cmd.emit.code entry)++branchCode rejected).length; simp;omega)
    simpa [code,cmd,List.getElem?_append_left jb] using rhs
  have right : At R (entry+cmd.emit.size) (branchCode rejected) := by
    intro j jb
    have eq:=lengthCode cmd.emit entry
    have rhs:=full (cmd.emit.size+j) (by unfold code;change cmd.emit.size+j<((cmd.emit.code entry)++branchCode rejected).length; simp only [List.length_append,eq];omega)
    change R[entry+(cmd.emit.size+j)]?=((cmd.emit.code entry)++branchCode rejected)[cmd.emit.size+j]? at rhs
    rw [List.getElem?_append_right (by omega),eq,Nat.add_sub_cancel_left,←Nat.add_assoc] at rhs
    exact rhs
  obtain ⟨j,jb,endA,matchU,earlyA,peakA⟩:=native_command_link cmd room σ w wide s u 1 eval R η entry c here left source
  let mid:=run R η c j
  have midTag : mid.mem 7=BitVec.ofNat w (if flag then 1 else 0) := by
    apply BitVec.eq_of_toNat_eq
    have small : (if flag then 1 else 0) < 2^w := by
      have pow : 1<2^w := one_lt_pow₀ (by decide) (by omega)
      split <;> omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    exact (matchU.mem 7 (Or.inl (by decide))).trans (by simp [u,NatState.put])
  obtain ⟨pcD,inp,out,frame,early,peak⟩:=branchRun η R mid _ rejected flag width endA right midTag
  have atInput : mid.input=c.input := matchU.input.trans source.input.symm
  have atOutput : mid.output=c.output := matchU.output.trans source.output.symm
  have time : j ≤ (loadFlag addr).emit.size+2 := by simpa [cmd] using jb
  refine ⟨j+3,by unfold allowance;omega,?_,?_,?_,?_,?_,?_⟩
  · rw [consecutive,pcD]
    rfl
  · rw [consecutive,inp,atInput]
  · rw [consecutive,out,atOutput]
  · intro l lo no7 no8
    rw [consecutive]
    apply (frame l no8).trans
    apply BitVec.eq_of_toNat_eq
    exact (matchU.mem l lo).trans ((by simp [u,NatState.put,Function.update_of_ne no7] :
      u.mem l=s.mem l).trans (source.mem l lo).symm)
  · intro k fit
    by_cases before : k<j
    · exact (earlyA _ before).2.2
    · rw [show k=j+(k-j) by omega,consecutive]
      exact early _ (by omega)
  · intro k fit
    by_cases before : k≤j
    · have h:=peakA k before
      exact ⟨h.1,h.2.trans (add_le_add_right (ENat.natCast_le_natCast.mpr (by unfold allowance;omega)) _)⟩
    · rw [show k=j+(k-j) by omega,consecutive]
      obtain ⟨coin,space⟩:=peak (k-j) (by omega)
      obtain ⟨pos,keep⟩:=peakA j le_rfl
      refine ⟨coin.trans pos,space.trans ?_⟩
      calc
        usedCells mid+2 ≤ (usedCells c+(j : ℕ∞))+2 := add_le_add_left keep _
        _ ≤ usedCells c+(allowance addr : ℕ) := by
          rw [add_assoc]
          exact add_le_add_right (by norm_cast;unfold allowance;omega) _
