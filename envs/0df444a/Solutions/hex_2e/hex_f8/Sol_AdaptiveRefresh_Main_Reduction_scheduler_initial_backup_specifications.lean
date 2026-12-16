-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_initial_backup_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T11:44:08.678882+00:00
-- url     : https://prove2.me/submissions/e89b4f0c-d872-4a07-9c2a-7df0b5fa2ce7

import Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
import Theorems.hex_71.hex_9f.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_filter_specifications
import Theorems.hex_fa.hex_60.Thm_AdaptiveRefresh_Main_Reduction_scheduler_birth_install_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
open VehicleRoutingSurvey.Routing


namespace AdaptiveRefresh.Main.Reduction

open private initialReportCell initialReportUnitRow from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
open private initialBackup from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialReportAddresses from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialBackupSetup from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private naturalDestination realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

private theorem initialBackupImported_schedulerInitialCopyFields_correct : (∀ (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (positive : 0 < s.nr 12)
    (separate : ∀ i < s.nr 30, ∀ j < s.nr 30, s.nr 28+s.nr 12*i ≠ s.nr 25+s.nr 12*j),
    let t := (arithmeticStep schedulerInitialCopyFields)^[7*s.nr 30+3] s
    t.pc = 9 ∧ t.halted = false ∧
      t.nr 28 = s.nr 28+s.nr 12*s.nr 30 ∧ t.nr 25 = s.nr 25+s.nr 12*s.nr 30 ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ a, a ≠ 8 → a ≠ 9 → a ≠ 13 → a ≠ 25 → a ≠ 28 → a ≠ 30 → t.nr a = s.nr a) ∧
      (∀ i < s.nr 30, t.nm (s.nr 25+s.nr 12*i) = s.nm (s.nr 28+s.nr 12*i)) ∧
      (∀ a, (∀ i < s.nr 30, a ≠ s.nr 25+s.nr 12*i) → t.nm a = s.nm a) ∧
      t.nr 8 = 0 ∧ t.nr 9 = 1) :=
  scheduler_initial_filter_specifications.2

private theorem initialBackupImported_birthRunBlocks : (∀ (setup next tail : List ArithmeticInstruction)
    (s : ArithmeticState) (setupTicks nextTicks : ℕ)
    (live : ((arithmeticStep setup)^[setupTicks] s).halted = false)
    (reaches : ((arithmeticStep setup)^[setupTicks] s).pc = setup.length)
    (nextLive : ((arithmeticStep next)^[nextTicks] {(arithmeticStep setup)^[setupTicks] s with pc := 0}).halted = false),
    let afterSetup := (arithmeticStep setup)^[setupTicks] s
    let u := {afterSetup with pc := 0}
    let code := setup ++ next.map (relocateBranch setup.length) ++ tail
    (arithmeticStep code)^[nextTicks+setupTicks] s = shiftPC setup.length ((arithmeticStep next)^[nextTicks] u)) :=
  scheduler_birth_install_specifications.2.1

private theorem initialBackupImported_contextAddress_injective : (∀ {bits c₁ c₂ a₁ a₂ : ℕ}
    (hc₁ : c₁ < 2 ^ bits) (hc₂ : c₂ < 2 ^ bits)
    (h : contextAddress bits c₁ a₁ = contextAddress bits c₂ a₂),
    c₁ = c₂ ∧ a₁ = a₂) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.1

private theorem initialBackupImported_contextAddressCode_correct : (∀ (tail : List ArithmeticInstruction)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false),
    let t := (arithmeticStep (contextAddressCode ++ tail))^[4 * s.nr 2 + 6] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = contextAddress (s.nr 2) (s.nr 1) (s.nr 0) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧ t.rr = s.rr) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.1

private theorem initialBackupImported_contextAddressCode_registers : (∀ (s : ArithmeticState) (steps reg : ℕ)
    (hr : reg < 3 ∨ 7 ≤ reg),
    let t := (arithmeticStep contextAddressCode)^[steps] s
    t.nr reg = s.nr reg ∧ t.rr = s.rr) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.1

private theorem initialBackupImported_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hlive : ((arithmeticStep block)^[steps] s.machine).halted = false),
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[steps]
        {s with machine := shiftPC leading.length s.machine} =
      {s with
        machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
        work := s.work + steps}) :=
  instruction_block_specifications.2.2.2.2.2.2.2.2.1

private theorem initialBackupChecked_schedulerInitialScratch_separated {bits next rows j : ℕ}
    (headroom : next+rows+3 ≤ 2^bits) (used : j < rows) :
    let capacity := 2^bits
    let flags := capacity-3-j
    next < flags ∧ flags < capacity-2 ∧ capacity-2 < capacity-1 ∧ capacity-1 < capacity := by
  dsimp only
  omega

private theorem initialBackupChecked_schedulerInitialScratch_address {bits scratch other : ℕ}
    (scratchFits : scratch < 2^bits) (otherFits : other < 2^bits) (distinct : scratch ≠ other)
    (a b : ℕ) :
    contextAddress bits scratch a ≠ contextAddress bits other b :=
  fun collision => distinct (initialBackupImported_contextAddress_injective scratchFits otherFits collision).1

private theorem initialBackupChecked_initialReportCell_stride (bits floor slot i : ℕ) :
    initialReportCell bits floor slot 0+(2*2^bits)*i = initialReportCell bits floor slot i := by
  simp only [initialReportCell,contextAddress,childDataCell]
  ring

private theorem initialBackupChecked_initialReport_residue (bits slot i : ℕ) (fits : slot < 2^bits) :
    contextAddress bits slot i % 2^bits = slot := by
  simp [contextAddress,Nat.add_mod,Nat.mod_eq_of_lt fits]

private theorem initialBackupChecked_initialReport_read_shadow (s t : ArithmeticState) (childPC scratch : ℕ)
    (sameBits : t.nr 2 = s.nr 2) (sameFloor : t.nr 56 = s.nr 56)
    (root : s.nr 1 = 1) (readSlot : t.nr 1 = scratch)
    (copied : ∀ i < 3*s.nm (initialReportCell (s.nr 2) (s.nr 56) 1 0)+1,
      t.nm (initialReportCell (s.nr 2) (s.nr 56) scratch i) =
        s.nm (initialReportCell (s.nr 2) (s.nr 56) 1 i)) :
    (readOutput (activeChildState t childPC)).map initialReportUnitRow =
      (readOutput (activeChildState s childPC)).map initialReportUnitRow := by
  have cells (i : ℕ) (inside : i < 3*s.nm (initialReportCell (s.nr 2) (s.nr 56) 1 0)+1) :
      (activeChildState t childPC).nm i = (activeChildState s childPC).nm i := by
    simpa only [activeChildState,contextBankView,initialReportCell,sameBits,sameFloor,root,readSlot] using copied i inside
  have count : (activeChildState t childPC).nm 0 = (activeChildState s childPC).nm 0 := cells 0 (by omega)
  simp only [readOutput,List.map_map,count,Function.comp_def]
  apply List.map_congr_left
  intro i member
  have inside := List.mem_range.mp member
  have bound : i < s.nm (initialReportCell (s.nr 2) (s.nr 56) 1 0) := by
    simpa only [activeChildState,contextBankView,root,initialReportCell] using inside
  simp only [initialReportUnitRow,cells (3*i+1) (by omega),cells (3*i+2) (by omega),cells (3*i+3) (by omega)]

private theorem initialBackupChecked_schedulerInitialCopy_report (s : ArithmeticState) (src dst : ℕ)
    (pc : s.pc = 0) (live : s.halted = false)
    (srcFits : src < 2^s.nr 2) (dstFits : dst < 2^s.nr 2) (different : src ≠ dst)
    (source : s.nr 28 = initialReportCell (s.nr 2) (s.nr 56) src 0)
    (target : s.nr 25 = initialReportCell (s.nr 2) (s.nr 56) dst 0)
    (width : s.nr 12 = 2*2^s.nr 2) :
    let t := (arithmeticStep schedulerInitialCopyFields)^[7*s.nr 30+3] s
    t.pc = schedulerInitialCopyFields.length ∧ t.halted = false ∧
      (∀ i < s.nr 30, t.nm (initialReportCell (s.nr 2) (s.nr 56) dst i) =
        s.nm (initialReportCell (s.nr 2) (s.nr 56) src i)) ∧
      (∀ a, (∀ i < s.nr 30, a ≠ initialReportCell (s.nr 2) (s.nr 56) dst i) → t.nm a = s.nm a) ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ a, a ∉ ([8,9,13,25,28,30] : List ℕ) → t.nr a = s.nr a) ∧ t.nr 9 = 1 := by
  have separate (i : ℕ) (_ : i < s.nr 30) (j : ℕ) (_ : j < s.nr 30) :
      s.nr 28+s.nr 12*i ≠ s.nr 25+s.nr 12*j := by
    rw [source,target,width,initialBackupChecked_initialReportCell_stride,initialBackupChecked_initialReportCell_stride]
    exact initialBackupChecked_schedulerInitialScratch_address srcFits dstFits different _ _
  obtain ⟨pos,alive,_,_,real,regs,keep,write,frame,_,one⟩ := initialBackupImported_schedulerInitialCopyFields_correct s pc live
    (by rw [width]; positivity) separate
  refine ⟨pos,alive,?_,?_,real,regs,?_,one⟩
  · simpa only [source,target,width,initialBackupChecked_initialReportCell_stride] using write
  · simpa only [target,width,initialBackupChecked_initialReportCell_stride] using frame
  · intro a held
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at held
    exact keep a held.1 held.2.1 held.2.2.1 held.2.2.2.1 held.2.2.2.2.1 held.2.2.2.2.2

private theorem initialBackupChecked_schedulerInitialCopy_root_restored (s : ArithmeticState) (original : ℕ → ℕ) (scratch : ℕ)
    (pc : s.pc = 0) (live : s.halted = false)
    (scratchFits : scratch < 2^s.nr 2) (rootFits : 1 < 2^s.nr 2) (distinct : scratch ≠ 1)
    (source : s.nr 28 = initialReportCell (s.nr 2) (s.nr 56) scratch 0)
    (target : s.nr 25 = initialReportCell (s.nr 2) (s.nr 56) 1 0)
    (width : s.nr 12 = 2*2^s.nr 2)
    (backup : ∀ i < s.nr 30,
      s.nm (initialReportCell (s.nr 2) (s.nr 56) scratch i) =
        original (initialReportCell (s.nr 2) (s.nr 56) 1 i))
    (outside : ∀ j, (∀ i < s.nr 30, j ≠ childDataCell i) →
      s.nm (contextAddress (s.nr 2) 1 (s.nr 56+j)) = original (contextAddress (s.nr 2) 1 (s.nr 56+j))) :
    let t := (arithmeticStep schedulerInitialCopyFields)^[7*s.nr 30+3] s
    contextBankView t.nm (s.nr 56) (s.nr 2) 1 = contextBankView original (s.nr 56) (s.nr 2) 1 := by
  obtain ⟨_,_,made,framed,_,_,_,_⟩ :=
    initialBackupChecked_schedulerInitialCopy_report s scratch 1 pc live scratchFits rootFits distinct source target width
  funext j
  by_cases changed : ∃ i < s.nr 30, j = childDataCell i
  · obtain ⟨i,hi,rfl⟩ := changed
    exact (made i hi).trans (backup i hi)
  · have same (i : ℕ) (hi : i < s.nr 30) : j ≠ childDataCell i := fun eq => changed ⟨i,hi,eq⟩
    exact (framed _ (fun i hi eq => same i hi (Nat.add_left_cancel
      (initialBackupImported_contextAddress_injective rootFits rootFits eq).2))).trans (outside j same)

private theorem initialBackupChecked_initialReportAddresses_correct (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (root : s.nr 1 = 1)
    (width : s.nr 12 = 2*2^s.nr 2)
    (cursor : s.nr 28 = initialReportCell (s.nr 2) (s.nr 56) 1 1)
    (room : 3 ≤ 2^s.nr 2) :
    let t := (arithmeticStep initialReportAddresses)^[4*s.nr 2+14] s
    t.pc = initialReportAddresses.length ∧ t.halted = false ∧ t.nr 8 = 0 ∧ t.nr 9 = 1 ∧
      t.nr 52 = 2^s.nr 2-2 ∧ t.nr 53 = 2^s.nr 2-3 ∧
      t.nr 54 = initialReportCell (s.nr 2) (s.nr 56) 1 0 ∧
      t.nr 51 = initialReportCell (s.nr 2) (s.nr 56) (2^s.nr 2-1) 0 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j = 1 ∨ j = 2 ∨ j = 12 ∨ 14 ≤ j →
        j ≠ 51 → j ≠ 52 → j ≠ 53 → j ≠ 54 → t.nr j = s.nr j) := by
  let first : List ArithmeticInstruction := [.natConst 0 1]
  let tail : List ArithmeticInstruction :=
    [.natConst 8 0,.natConst 9 1,.natConst 13 3,.natSub 52 4 13,.natSub 53 52 9,
      .natSub 54 28 12,.natAdd 51 54 52]
  let u : ArithmeticState := {s with pc := 0,nr := Function.update s.nr 0 1}
  have prepare : (arithmeticStep first)^[1] s = shiftPC 1 u := by
    simp [first,u,shiftPC,arithmeticStep,pc,live]
  let k := 4*s.nr 2+6
  let q := (arithmeticStep contextAddressCode)^[k] u
  have address : q.pc = 9 ∧ q.halted = false ∧ q.nr 4 = 2^s.nr 2+1 ∧
      q.nm = s.nm ∧ q.rm = s.rm ∧ q.rr = s.rr := by
    have facts := initialBackupImported_contextAddressCode_correct [] u rfl live
    simpa [q,k,u,root,contextAddress] using
      (show _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨facts.1,facts.2.1,facts.2.2.1,facts.2.2.2.1,
        facts.2.2.2.2.1,facts.2.2.2.2.2.2⟩)
  obtain ⟨qPc,qLive,scale,nm,rm,rr⟩ := address
  have entry : (arithmeticStep initialReportAddresses)^[k+1] s = shiftPC 1 q := by
    have reset : {(arithmeticStep first)^[1] s with pc := 0} = u := by rw [prepare]; rfl
    have link := initialBackupImported_birthRunBlocks first contextAddressCode tail s 1 k
      (by rw [prepare]; exact live) (by rw [prepare]; rfl) (by rw [reset]; exact qLive)
    dsimp only at link
    rw [reset] at link
    exact link
  have keep (j : ℕ) (safe : j ≠ 0) (fixed : j < 3 ∨ 7 ≤ j) : q.nr j = s.nr j :=
    (initialBackupImported_contextAddressCode_registers u k j fixed).1.trans (by simp [u,safe])
  have rootBase : q.nr 28-q.nr 12 = initialReportCell (s.nr 2) (s.nr 56) 1 0 := by
    rw [keep 28 (by decide) (by decide),keep 12 (by decide) (by decide),cursor,width]
    have next := initialBackupChecked_initialReportCell_stride (s.nr 2) (s.nr 56) 1 1
    rw [Nat.mul_one] at next
    rw [← next,Nat.add_sub_cancel]
  have backupBase :
      initialReportCell (s.nr 2) (s.nr 56) 1 0+(2^s.nr 2+1-3) =
        initialReportCell (s.nr 2) (s.nr 56) (2^s.nr 2-1) 0 := by
    simp only [initialReportCell,contextAddress]
    omega
  have step (i : ℕ) (hi : i < 7) : initialReportAddresses[10+i]? = tail[i]? := by
    have before : (first++contextAddressCode.map (relocateBranch 1)).length = 10 := rfl
    change ((first++contextAddressCode.map (relocateBranch 1))++tail)[10+i]? = _
    rw [List.getElem?_append_right (by rw [before]; omega),before,Nat.add_sub_cancel_left]
  dsimp only
  rw [show 4*s.nr 2+14 = 7+(k+1) by dsimp [k]; omega,Function.iterate_add_apply,entry]
  simp [Function.iterate_succ_apply',arithmeticStep,shiftPC,qPc,qLive,step 0 (by decide),
    step 1 (by decide),step 2 (by decide),step 3 (by decide),step 4 (by decide),step 5 (by decide),
    step 6 (by decide),tail,scale,rootBase,backupBase,nm,rm,rr]
  refine ⟨rfl,by omega,?_,keep 1 (by decide) (by decide),keep 2 (by decide) (by decide),
    keep 12 (by decide) (by decide),?_⟩
  · have same : 2^s.nr 2+1-3 = 2^s.nr 2-2 := by omega
    rwa [same] at backupBase
  · intro j safe h51 h52 h53 h54
    simpa [h51,h52,h53,h54,Function.update_of_ne (show j ≠ 8 by omega),
      Function.update_of_ne (show j ≠ 9 by omega),Function.update_of_ne (show j ≠ 13 by omega)]
      using keep j (by omega) (by omega)

private theorem initialBackup_ready (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (root : s.nr 1 = 1)
    (width : s.nr 12 = 2*2^s.nr 2)
    (cursor : s.nr 28 = initialReportCell (s.nr 2) (s.nr 56) 1 1)
    (room : 3 ≤ 2^s.nr 2) :
    let front := initialReportAddresses ++ initialBackupSetup
    let t := (arithmeticStep front)^[4*s.nr 2+20] s
    t.pc = front.length ∧ t.halted = false ∧ t.nr 1 = 1 ∧
      t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧ t.nr 12 = 2*2^s.nr 2 ∧
      t.nr 52 = 2^s.nr 2-2 ∧ t.nr 53 = 2^s.nr 2-3 ∧ t.nr 55 = s.nr 60 ∧
      t.nr 28 = initialReportCell (s.nr 2) (s.nr 56) 1 0 ∧ t.nr 54 = t.nr 28 ∧
      t.nr 25 = initialReportCell (s.nr 2) (s.nr 56) (2^s.nr 2-1) 0 ∧
      t.nr 30 = 3*s.nr 60+1 ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nr 51 = t.nr 25 ∧ t.nr 59 = s.nr 59 ∧ t.nr 60 = s.nr 60 := by
  let a := 4*s.nr 2+14
  let q := (arithmeticStep initialReportAddresses)^[a] s
  let u := {q with pc := 0}
  let z := (arithmeticStep initialBackupSetup)^[6] u
  obtain ⟨arrived,alive,zero,one,dir,flags,read,write,nat,real,regs,control⟩ :=
    initialBackupChecked_initialReportAddresses_correct s pc live root width cursor room
  have zFields : z.pc = initialBackupSetup.length ∧ z.halted = false ∧
      z.nr 55 = s.nr 60 ∧ z.nr 28 = q.nr 54 ∧ z.nr 25 = q.nr 51 ∧ z.nr 30 = 3*s.nr 60+1 ∧
      z.nm = s.nm ∧ z.rm = s.rm ∧ z.rr = s.rr ∧
      (∀ j, j ≠ 25 → j ≠ 28 → j ≠ 30 → j ≠ 55 → z.nr j = q.nr j) := by
    have count : q.nr 60 = s.nr 60 := control 60 (by decide) (by decide) (by decide) (by decide) (by decide)
    have qLive : q.halted = false := alive
    have qZero : q.nr 8 = 0 := zero
    have qOne : q.nr 9 = 1 := one
    have qNat : q.nm = s.nm := nat
    have qReal : q.rm = s.rm := real
    have qRegs : q.rr = s.rr := regs
    simp [z,u,initialBackupSetup,arithmeticStep,Function.iterate_succ_apply',qLive,qZero,qOne,count,qNat,qReal,qRegs,
      Nat.add_assoc]
    refine ⟨by omega,?_⟩
    intro j h25 h28 h30 h55
    simp [h25,h28,h30,h55]
  obtain ⟨pos,zLive,len,src,dst,count,zNat,zReal,zRegs,keep⟩ := zFields
  have linear : initialBackupSetup.map (relocateBranch initialReportAddresses.length) = initialBackupSetup := rfl
  have actual : (arithmeticStep (initialReportAddresses++initialBackupSetup))^[4*s.nr 2+20] s =
      shiftPC initialReportAddresses.length z := by
    simpa only [linear,List.append_nil,show 6+a = 4*s.nr 2+20 by dsimp [a]; omega] using
      initialBackupImported_birthRunBlocks initialReportAddresses initialBackupSetup [] s a 6 alive arrived zLive
  have held (j : ℕ) (ok : j = 1 ∨ j = 2 ∨ j = 12 ∨ 14 ≤ j)
      (different : j ∉ ([25,28,30,51,52,53,54,55] : List ℕ)) :
      z.nr j = s.nr j := by
    have ne (r : ℕ) (h : r ∈ ([25,28,30,51,52,53,54,55] : List ℕ)) : j ≠ r := fun eq => different (eq.symm ▸ h)
    exact (keep j (ne 25 (by decide)) (ne 28 (by decide)) (ne 30 (by decide)) (ne 55 (by decide))).trans
      (control j ok (ne 51 (by decide)) (ne 52 (by decide)) (ne 53 (by decide)) (ne 54 (by decide)))
  dsimp only
  rw [actual]
  exact ⟨by simp only [shiftPC,List.length_append,pos],zLive,(held 1 (by decide) (by decide)).trans root,
    held 2 (by decide) (by decide),held 56 (by decide) (by decide),(held 12 (by decide) (by decide)).trans width,
    (keep 52 (by decide) (by decide) (by decide) (by decide)).trans dir,
    (keep 53 (by decide) (by decide) (by decide) (by decide)).trans flags,len,src.trans read,
    (keep 54 (by decide) (by decide) (by decide) (by decide)).trans src.symm,dst.trans write,
    count,zNat,zReal,zRegs,(keep 51 (by decide) (by decide) (by decide) (by decide)).trans dst.symm,
    held 59 (by decide) (by decide),held 60 (by decide) (by decide)⟩

private theorem initialBackup_correct (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (root : s.nr 1 = 1)
    (width : s.nr 12 = 2*2^s.nr 2)
    (cursor : s.nr 28 = initialReportCell (s.nr 2) (s.nr 56) 1 1)
    (space : 3 ≤ 2^s.nr 2) :
    let ticks := 4*s.nr 2+24+7*(3*s.nr 60+1)
    let scratch := 2^s.nr 2-1
    let t := (arithmeticStep initialBackup)^[ticks] s
    t.pc = initialBackup.length ∧ t.halted = false ∧ t.nr 1 = 1 ∧ t.nr 2 = s.nr 2 ∧
      t.nr 12 = s.nr 12 ∧ t.nr 56 = s.nr 56 ∧ t.nr 28 = s.nr 28 ∧
      t.nr 52 = scratch-1 ∧ t.nr 53 = scratch-2 ∧ t.nr 55 = s.nr 60 ∧
      (∀ i < 3*s.nr 60+1, t.nm (initialReportCell (s.nr 2) (s.nr 56) scratch i) =
        s.nm (initialReportCell (s.nr 2) (s.nr 56) 1 i)) ∧
      (∀ a, (∀ i < 3*s.nr 60+1, a ≠ initialReportCell (s.nr 2) (s.nr 56) scratch i) →
        t.nm a = s.nm a) ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nr 9 = 1 ∧ t.nr 51 = initialReportCell (s.nr 2) (s.nr 56) scratch 0 ∧
      t.nr 54 = initialReportCell (s.nr 2) (s.nr 56) 1 0 ∧ t.nr 59 = s.nr 59 ∧ t.nr 60 = s.nr 60 := by
  let front := initialReportAddresses++initialBackupSetup
  let tail : List ArithmeticInstruction := [.natAdd 28 54 12]
  let a := 4*s.nr 2+20
  let v := (arithmeticStep front)^[a] s
  let u : ArithmeticState := {v with pc := 0}
  let scratch := 2^s.nr 2-1
  obtain ⟨pos,alive,slot,bits,floor,stride,dir,flags,rows,src,start,dst,cells,nat,real,regs,backupStart,allocation,left⟩ :=
    initialBackup_ready s pc live root width cursor space
  let k := 7*(3*s.nr 60+1)+3
  let q := (arithmeticStep schedulerInitialCopyFields)^[k] u
  have inside : 1 < 2^u.nr 2 := by change 1 < 2^v.nr 2; rw [bits]; omega
  have spare : scratch < 2^u.nr 2 := by change scratch < 2^v.nr 2; rw [bits]; dsimp [scratch]; omega
  have distinct : (1 : ℕ) ≠ scratch := by dsimp [scratch]; omega
  have copied := initialBackupChecked_schedulerInitialCopy_report u 1 scratch rfl alive inside spare distinct
    (by simpa only [show u.nr 2 = s.nr 2 from bits,show u.nr 56 = s.nr 56 from floor] using src)
    (by simpa only [show u.nr 2 = s.nr 2 from bits,show u.nr 56 = s.nr 56 from floor] using dst)
    (by simpa only [show u.nr 2 = s.nr 2 from bits] using stride)
  dsimp only at copied
  rw [show u.nr 30 = 3*s.nr 60+1 from cells,
    show u.nr 2 = s.nr 2 from bits,show u.nr 56 = s.nr 56 from floor] at copied
  obtain ⟨endCopy,qLive,backup,framing,keptReal,keptRegs,control,one⟩ := copied
  have run : (arithmeticStep initialBackup)^[k+a] s = shiftPC front.length q :=
    initialBackupImported_birthRunBlocks front schedulerInitialCopyFields tail s a k alive pos qLive
  have fetch : initialBackup[front.length+schedulerInitialCopyFields.length]? = some (.natAdd 28 54 12) := by
    let baseCode := front ++ schedulerInitialCopyFields.map (relocateBranch front.length)
    have size : baseCode.length = front.length+schedulerInitialCopyFields.length := by simp [baseCode]
    have code : initialBackup = baseCode++tail := by simp only [initialBackup,baseCode,front,tail,List.append_assoc]
    rw [code,← size,List.getElem?_append_right le_rfl,Nat.sub_self] <;> rfl
  have returned : q.nr 54+q.nr 12 = s.nr 28 := by
    rw [control 54 (by decide),control 12 (by decide),show u.nr 54 = v.nr 28 from start,
      show u.nr 12 = 2*2^s.nr 2 from stride,src,cursor]
    simpa only [Nat.mul_one] using initialBackupChecked_initialReportCell_stride (s.nr 2) (s.nr 56) 1 1
  have qPos : q.pc = schedulerInitialCopyFields.length := endCopy
  have qRuns : q.halted = false := qLive
  have qControl (j : ℕ) (safe : j ∉ ([8,9,13,25,28,30] : List ℕ)) : q.nr j = u.nr j := control j safe
  have qRoot : q.nr 1 = 1 := (qControl 1 (by decide)).trans slot
  have qWidth : q.nr 2 = s.nr 2 := (qControl 2 (by decide)).trans bits
  have qStride : q.nr 12 = s.nr 12 := (qControl 12 (by decide)).trans (stride.trans width.symm)
  have qFloor : q.nr 56 = s.nr 56 := (qControl 56 (by decide)).trans floor
  have qDirectory : q.nr 52 = scratch-1 := (qControl 52 (by decide)).trans (dir.trans (by dsimp [scratch]; omega))
  have qFlags : q.nr 53 = scratch-2 := (qControl 53 (by decide)).trans (flags.trans (by dsimp [scratch]; omega))
  have qRows : q.nr 55 = s.nr 60 := (qControl 55 (by decide)).trans rows
  have qReal : q.rm = s.rm := keptReal.trans real
  have qRealRegisters : q.rr = s.rr := keptRegs.trans regs
  have qOne : q.nr 9 = 1 := one
  have qShadow : q.nr 51 = initialReportCell (s.nr 2) (s.nr 56) scratch 0 :=
    (qControl 51 (by decide)).trans (backupStart.trans dst)
  have qReport : q.nr 54 = initialReportCell (s.nr 2) (s.nr 56) 1 0 :=
    (qControl 54 (by decide)).trans (start.trans src)
  have qAllocation : q.nr 59 = s.nr 59 := (qControl 59 (by decide)).trans allocation
  have qRemaining : q.nr 60 = s.nr 60 := (qControl 60 (by decide)).trans left
  dsimp only
  rw [show 4*s.nr 2+24+7*(3*s.nr 60+1) = (k+a)+1 by dsimp [k,a]; omega,Function.iterate_succ_apply',run]
  simp only [arithmeticStep,shiftPC,qPos,qRuns,fetch,Bool.false_eq_true,if_false]
  simp [initialBackup,front,Nat.add_assoc,qRoot,qWidth,qStride,qFloor,qDirectory,qFlags,qRows,
    qReal,qRealRegisters,qOne,qShadow,qReport,qAllocation,qRemaining,scratch]
  exact ⟨by simpa only [qReport,qStride] using returned,
    (fun i hi => (backup i (by omega)).trans (congrFun nat _)),
    fun addr linked => (framing addr (fun i hi => linked i (by omega))).trans (congrFun nat _)⟩

private theorem initialBackupChecked_initialBackup_online (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre initialBackup post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (root : s.machine.nr 1 = 1) (width : s.machine.nr 12 = 2*2^s.machine.nr 2)
    (cursor : s.machine.nr 28 = initialReportCell (s.machine.nr 2) (s.machine.nr 56) 1 1)
    (space : 3 ≤ 2^s.machine.nr 2) :
    let ticks := 4*s.machine.nr 2+24+7*(3*s.machine.nr 60+1)
    let bits := s.machine.nr 2
    let floor := s.machine.nr 56
    let scratch := 2^bits-1
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+initialBackup.length ∧ t.machine.halted = false ∧
      t.machine.nr 1 = 1 ∧ t.machine.nr 2 = bits ∧ t.machine.nr 12 = s.machine.nr 12 ∧
      t.machine.nr 56 = floor ∧ t.machine.nr 28 = s.machine.nr 28 ∧
      t.machine.nr 52 = scratch-1 ∧ t.machine.nr 53 = scratch-2 ∧ t.machine.nr 55 = s.machine.nr 60 ∧
      (∀ i < 3*s.machine.nr 60+1, t.machine.nm (initialReportCell bits floor scratch i) =
        s.machine.nm (initialReportCell bits floor 1 i)) ∧
      (∀ ctx < 2^bits, ctx ≠ scratch → ∀ i,
        t.machine.nm (contextAddress bits ctx (floor+i)) = s.machine.nm (contextAddress bits ctx (floor+i))) ∧
      t.machine.rm = s.machine.rm ∧
      t.machine.nr 9 = 1 ∧ t.machine.nr 51 = initialReportCell bits floor scratch 0 ∧
      t.machine.nr 54 = initialReportCell bits floor 1 0 ∧
      t.machine.nr 59 = s.machine.nr 59 ∧ t.machine.nr 60 = s.machine.nr 60 ∧
      (∀ a, (∀ i < 3*s.machine.nr 60+1, a ≠ initialReportCell bits floor scratch i) →
        t.machine.nm a = s.machine.nm a) := by
  let u : InteractionState := {s with machine := {s.machine with pc := 0}}
  let k := 4*s.machine.nr 2+24+7*(3*s.machine.nr 60+1)
  let q := (arithmeticStep initialBackup)^[k] u.machine
  obtain ⟨pos,alive,slot,bits,stride,floor,read,dir,flags,rows,saved,other,real,_,one,shadow,report,allocation,left⟩ :=
    initialBackup_correct u.machine rfl live root width cursor space
  have placed := initialBackupImported_embedCoreBlock_liveRun pre initialBackup post n m 0 T ε G false S ω u k running alive
  have start : ({u with machine := shiftPC pre.length u.machine} : InteractionState) = s := by
    simpa [u,shiftPC,← pc]
  rw [← layout,start] at placed
  dsimp only
  rw [placed]
  refine ⟨rfl,congrArg (pre.length+·) pos,alive,slot,bits,stride,floor,read,dir,flags,rows,saved,?_,real,
    one,shadow,report,allocation,left,other⟩
  intro ctx fits distinct i
  apply other
  intro j _ same
  change contextAddress (s.machine.nr 2) ctx (s.machine.nr 56+i) =
    contextAddress (s.machine.nr 2) (2^s.machine.nr 2-1) (s.machine.nr 56+childDataCell j) at same
  exact distinct (initialBackupImported_contextAddress_injective fits (by omega) same).1

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private initialReportCell initialReportUnitRow from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
open private initialBackup from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialReportAddresses from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

theorem solution :
  (∀ {bits next rows j : ℕ}
    (headroom : next+rows+3 ≤ 2^bits) (used : j < rows),
    let capacity := 2^bits
    let flags := capacity-3-j
    next < flags ∧ flags < capacity-2 ∧ capacity-2 < capacity-1 ∧ capacity-1 < capacity) ∧
  (∀ {bits scratch other : ℕ}
    (scratchFits : scratch < 2^bits) (otherFits : other < 2^bits) (distinct : scratch ≠ other)
    (a b : ℕ),
    contextAddress bits scratch a ≠ contextAddress bits other b) ∧
  (∀ (bits floor slot i : ℕ),
    initialReportCell bits floor slot 0+(2*2^bits)*i = initialReportCell bits floor slot i) ∧
  (∀ (bits slot i : ℕ) (fits : slot < 2^bits),
    contextAddress bits slot i % 2^bits = slot) ∧
  (∀ (s t : ArithmeticState) (childPC scratch : ℕ)
    (sameBits : t.nr 2 = s.nr 2) (sameFloor : t.nr 56 = s.nr 56)
    (root : s.nr 1 = 1) (readSlot : t.nr 1 = scratch)
    (copied : ∀ i < 3*s.nm (initialReportCell (s.nr 2) (s.nr 56) 1 0)+1,
      t.nm (initialReportCell (s.nr 2) (s.nr 56) scratch i) =
        s.nm (initialReportCell (s.nr 2) (s.nr 56) 1 i)),
    (readOutput (activeChildState t childPC)).map initialReportUnitRow =
      (readOutput (activeChildState s childPC)).map initialReportUnitRow) ∧
  (∀ (s : ArithmeticState) (src dst : ℕ)
    (pc : s.pc = 0) (live : s.halted = false)
    (srcFits : src < 2^s.nr 2) (dstFits : dst < 2^s.nr 2) (different : src ≠ dst)
    (source : s.nr 28 = initialReportCell (s.nr 2) (s.nr 56) src 0)
    (target : s.nr 25 = initialReportCell (s.nr 2) (s.nr 56) dst 0)
    (width : s.nr 12 = 2*2^s.nr 2),
    let t := (arithmeticStep schedulerInitialCopyFields)^[7*s.nr 30+3] s
    t.pc = schedulerInitialCopyFields.length ∧ t.halted = false ∧
      (∀ i < s.nr 30, t.nm (initialReportCell (s.nr 2) (s.nr 56) dst i) =
        s.nm (initialReportCell (s.nr 2) (s.nr 56) src i)) ∧
      (∀ a, (∀ i < s.nr 30, a ≠ initialReportCell (s.nr 2) (s.nr 56) dst i) → t.nm a = s.nm a) ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ a, a ∉ ([8,9,13,25,28,30] : List ℕ) → t.nr a = s.nr a) ∧ t.nr 9 = 1) ∧
  (∀ (s : ArithmeticState) (original : ℕ → ℕ) (scratch : ℕ)
    (pc : s.pc = 0) (live : s.halted = false)
    (scratchFits : scratch < 2^s.nr 2) (rootFits : 1 < 2^s.nr 2) (distinct : scratch ≠ 1)
    (source : s.nr 28 = initialReportCell (s.nr 2) (s.nr 56) scratch 0)
    (target : s.nr 25 = initialReportCell (s.nr 2) (s.nr 56) 1 0)
    (width : s.nr 12 = 2*2^s.nr 2)
    (backup : ∀ i < s.nr 30,
      s.nm (initialReportCell (s.nr 2) (s.nr 56) scratch i) =
        original (initialReportCell (s.nr 2) (s.nr 56) 1 i))
    (outside : ∀ j, (∀ i < s.nr 30, j ≠ childDataCell i) →
      s.nm (contextAddress (s.nr 2) 1 (s.nr 56+j)) = original (contextAddress (s.nr 2) 1 (s.nr 56+j))),
    let t := (arithmeticStep schedulerInitialCopyFields)^[7*s.nr 30+3] s
    contextBankView t.nm (s.nr 56) (s.nr 2) 1 = contextBankView original (s.nr 56) (s.nr 2) 1) ∧
  (∀ (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (root : s.nr 1 = 1)
    (width : s.nr 12 = 2*2^s.nr 2)
    (cursor : s.nr 28 = initialReportCell (s.nr 2) (s.nr 56) 1 1)
    (room : 3 ≤ 2^s.nr 2),
    let t := (arithmeticStep initialReportAddresses)^[4*s.nr 2+14] s
    t.pc = initialReportAddresses.length ∧ t.halted = false ∧ t.nr 8 = 0 ∧ t.nr 9 = 1 ∧
      t.nr 52 = 2^s.nr 2-2 ∧ t.nr 53 = 2^s.nr 2-3 ∧
      t.nr 54 = initialReportCell (s.nr 2) (s.nr 56) 1 0 ∧
      t.nr 51 = initialReportCell (s.nr 2) (s.nr 56) (2^s.nr 2-1) 0 ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j = 1 ∨ j = 2 ∨ j = 12 ∨ 14 ≤ j →
        j ≠ 51 → j ≠ 52 → j ≠ 53 → j ≠ 54 → t.nr j = s.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre initialBackup post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (root : s.machine.nr 1 = 1) (width : s.machine.nr 12 = 2*2^s.machine.nr 2)
    (cursor : s.machine.nr 28 = initialReportCell (s.machine.nr 2) (s.machine.nr 56) 1 1)
    (space : 3 ≤ 2^s.machine.nr 2),
    let ticks := 4*s.machine.nr 2+24+7*(3*s.machine.nr 60+1)
    let bits := s.machine.nr 2
    let floor := s.machine.nr 56
    let scratch := 2^bits-1
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+initialBackup.length ∧ t.machine.halted = false ∧
      t.machine.nr 1 = 1 ∧ t.machine.nr 2 = bits ∧ t.machine.nr 12 = s.machine.nr 12 ∧
      t.machine.nr 56 = floor ∧ t.machine.nr 28 = s.machine.nr 28 ∧
      t.machine.nr 52 = scratch-1 ∧ t.machine.nr 53 = scratch-2 ∧ t.machine.nr 55 = s.machine.nr 60 ∧
      (∀ i < 3*s.machine.nr 60+1, t.machine.nm (initialReportCell bits floor scratch i) =
        s.machine.nm (initialReportCell bits floor 1 i)) ∧
      (∀ ctx < 2^bits, ctx ≠ scratch → ∀ i,
        t.machine.nm (contextAddress bits ctx (floor+i)) = s.machine.nm (contextAddress bits ctx (floor+i))) ∧
      t.machine.rm = s.machine.rm ∧
      t.machine.nr 9 = 1 ∧ t.machine.nr 51 = initialReportCell bits floor scratch 0 ∧
      t.machine.nr 54 = initialReportCell bits floor 1 0 ∧
      t.machine.nr 59 = s.machine.nr 59 ∧ t.machine.nr 60 = s.machine.nr 60 ∧
      (∀ a, (∀ i < 3*s.machine.nr 60+1, a ≠ initialReportCell bits floor scratch i) →
        t.machine.nm a = s.machine.nm a)) :=
  ⟨@initialBackupChecked_schedulerInitialScratch_separated, @initialBackupChecked_schedulerInitialScratch_address, @initialBackupChecked_initialReportCell_stride, @initialBackupChecked_initialReport_residue, @initialBackupChecked_initialReport_read_shadow, @initialBackupChecked_schedulerInitialCopy_report, @initialBackupChecked_schedulerInitialCopy_root_restored, @initialBackupChecked_initialReportAddresses_correct, @initialBackupChecked_initialBackup_online⟩

#print axioms solution
