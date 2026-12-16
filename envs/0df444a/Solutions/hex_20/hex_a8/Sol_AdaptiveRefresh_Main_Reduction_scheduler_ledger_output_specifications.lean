-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_ledger_output_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T23:33:43.784405+00:00
-- url     : https://prove2.me/submissions/f1a3aefd-6f17-419c-a85c-742a3bc3cc07

import Definitions.hex_08.hex_03.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerOutput
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_3b.hex_bc.Thm_AdaptiveRefresh_Main_Reduction_scheduler_ledger_specifications
import Theorems.hex_5d.hex_5c.Thm_AdaptiveRefresh_Main_Reduction_scheduler_packed_row_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main.RAMImplementation

open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private naturalDestination realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private packedView from Definitions.hex_37.hex_51.Def_AdaptiveRefresh_Main_Reduction_SchedulerPackedRows
open private ownerAddressInput packedRowInput placeCode eraseLedgerPrepareCode from Definitions.hex_08.hex_03.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerOutput

namespace AdaptiveRefresh.Main.Reduction

theorem output_relocateBranch_liveRun : (∀ (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) :=
  instruction_block_specifications.2.2.2.2.2.2.2.1

theorem output_relocateBranch_add : (∀ (x y : ℕ) (op : ArithmeticInstruction),
    relocateBranch x (relocateBranch y op) = relocateBranch (x+y) op) :=
  instruction_block_specifications.2.2.2.2.2.2.2.2.2.2.1

theorem output_contextAddressCode_correct : (∀ (tail : List ArithmeticInstruction)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false),
    let t := (arithmeticStep (contextAddressCode ++ tail))^[4 * s.nr 2 + 6] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = contextAddress (s.nr 2) (s.nr 1) (s.nr 0) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧ t.rr = s.rr) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.1

theorem output_contextAddressCode_registers : (∀ (s : ArithmeticState) (steps reg : ℕ)
    (hr : reg < 3 ∨ 7 ≤ reg),
    let t := (arithmeticStep contextAddressCode)^[steps] s
    t.nr reg = s.nr reg ∧ t.rr = s.rr) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.1

theorem output_ledger_address_outside_io : (∀ {b offset logical : ℕ} (above : offset ≤ logical),
    offset ≤ contextAddress b 0 logical) :=
  scheduler_ledger_specifications.2.2.1

theorem output_ledgerOwnerAddress_injective : (∀ (b offset : ℕ),
    Function.Injective (ledgerOwnerAddress b offset)) :=
  scheduler_ledger_specifications.2.2.2.1

theorem LedgerNode.output_above : (∀ {b offset address : ℕ} (h : LedgerNode b offset address),
    offset ≤ address) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.1

theorem LedgerNode.output_ne_owner : (∀ {b offset address : ℕ} (h : LedgerNode b offset address) (i : ℕ),
    address ≠ ledgerOwnerAddress b offset i) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.1

theorem LedgerNode.output_ne_link : (∀ {b offset a p field : ℕ} (aNode : LedgerNode b offset a)
    (pNode : LedgerNode b offset p) (positive : 0 < field) (small : field < 4),
    a ≠ p+field*(8*2^b)) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.1

theorem LedgerNode.output_owner_ne_link : (∀ {b offset p field : ℕ} (pNode : LedgerNode b offset p)
    (i : ℕ),
    ledgerOwnerAddress b offset i ≠ p+field*(8*2^b)) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem output_linkLedgerRow_correct : (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep linkLedgerRowCode)^[10] s
    let h := s.nr 45
    let p := s.nr 44
    let d := s.nr 41
    let next := s.nm (h+d)
    t.pc = 10 ∧ t.halted = false ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nm = Function.update (Function.update (Function.update (Function.update
        s.nm (p+d) next) (p+d+d) h) (h+d) p) (next+d+d) p ∧
      ∀ j, j ≠ 46 → j ≠ 47 → j ≠ 48 → j ≠ 49 → t.nr j = s.nr j) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem output_unlinkLedgerRow_correct : (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep unlinkLedgerRowCode)^[9] s
    let p := s.nr 44
    let d := s.nr 41
    let next := s.nm (p+d)
    let prev := s.nm (p+d+d)
    t.pc = 9 ∧ t.halted = false ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nm = Function.update (Function.update s.nm (prev+d) next) (next+d+d) prev ∧
      ∀ j, j ≠ 46 → j ≠ 47 → j ≠ 48 → j ≠ 49 → t.nr j = s.nr j) :=
  scheduler_ledger_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem output_schedulerPackedInsert_correct : (∀ (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 0 = 0) (one : s.nr 1 = 1),
    let t := (arithmeticStep schedulerPackedInsert)^[14] s
    let count := s.nm 0
    let row := exactOutputHead count
    t.pc = 14 ∧ t.halted = false ∧
      t.nm = Function.update (Function.update (Function.update (Function.update
        (Function.update s.nm row (s.nr 3)) (row+1) (s.nr 8)) (row+1+1) (s.nr 9))
        (s.nr 30) (count+1)) 0 (count+1) ∧
      t.rm = Function.update s.rm count (s.rr 0)) :=
  scheduler_packed_row_specifications.1

theorem output_schedulerPackedDelete_correct : (∀ (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (zero : s.nr 0 = 0) (one : s.nr 1 = 1),
    let t := (arithmeticStep schedulerPackedDelete)^[28] s
    let tail := s.nm 0-1
    let pos := s.nm (s.nr 30)
    let tailHead := exactOutputHead tail
    let dest := exactOutputHead (pos-1)
    t.pc = 28 ∧ t.halted = false ∧
      t.nm = Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update s.nm dest (s.nm tailHead)) (dest+1) (s.nm (tailHead+1)))
        (dest+1+1) (s.nm (tailHead+1+1))) (s.nr 32) pos) 0 tail) (s.nr 30) 0 ∧
      t.rm = Function.update s.rm (pos-1) (s.rm tail)) :=
  scheduler_packed_row_specifications.2.1

theorem output_scratchPackedInsert_projects : (∀ (s : ArithmeticState),
    packedView ((arithmeticStep scratchPackedInsert)^[14] s) =
       (arithmeticStep schedulerPackedInsert)^[14] (packedView s)) :=
  scheduler_packed_row_specifications.2.2.2.2.1

theorem output_scratchPackedInsert_readOutput : (∀ (s : ArithmeticState) (pc : s.pc = 0)
    (live : s.halted = false) (zero : s.nr 64 = 0) (one : s.nr 65 = 1)
    (outside : 3*(s.nm 0+1) < s.nr 94),
    readOutput ((arithmeticStep scratchPackedInsert)^[14] s) =
      readOutput s ++ [⟨s.nr 67,s.nr 72,s.nr 73,s.rr 64⟩]) :=
  scheduler_packed_row_specifications.2.2.2.2.2.2.1

theorem output_scratchPackedDelete_projects : (∀ (s : ArithmeticState),
    packedView ((arithmeticStep scratchPackedDelete)^[28] s) =
       (arithmeticStep schedulerPackedDelete)^[28] (packedView s)) :=
  scheduler_packed_row_specifications.2.2.2.2.2.1

theorem output_scratchPackedDelete_readOutput : (∀ (s : ArithmeticState) (pc : s.pc = 0)
    (live : s.halted = false) (zero : s.nr 64 = 0) (one : s.nr 65 = 1)
    (slot : ℕ) (pos : s.nm (s.nr 94) = slot+1) (inside : slot < s.nm 0)
    (outsideVictim : 3*s.nm 0 < s.nr 94) (outsideTail : 3*s.nm 0 < s.nr 96),
    let t := (arithmeticStep scratchPackedDelete)^[28] s
    (readOutput t).length = s.nm 0-1 ∧
      ∀ i < s.nm 0-1,
        (readOutput t)[i]? = (readOutput s)[if i = slot then s.nm 0-1 else i]?) :=
  scheduler_packed_row_specifications.2.2.2.2.2.2.2.1

theorem output_scratchPacked_preservesCoordinator : (∀ (s : ArithmeticState) (delete : Bool) (j : ℕ) (h : j < 64),
    let code := if delete then scratchPackedDelete else scratchPackedInsert
    let t := (arithmeticStep code)^[if delete then 28 else 14] s
    t.nr j = s.nr j ∧ t.rr j = s.rr j) :=
  scheduler_packed_row_specifications.2.2.2.2.2.2.2.2.1

private theorem arithmeticRun_preserves_register {p : List ArithmeticInstruction}
    {s : ArithmeticState} {r : ℕ} (ticks : ℕ)
    (hN : ∀ ins ∈ p, naturalDestination ins ≠ some r)
    (hR : ∀ ins ∈ p, realDestination ins ≠ some r) :
    let t := (arithmeticStep p)^[ticks] s
    t.nr r = s.nr r ∧ t.rr r = s.rr r := by
  have hStep (q : ArithmeticState) :
      (arithmeticStep p q).nr r = q.nr r ∧ (arithmeticStep p q).rr r = q.rr r := by
    by_cases hh : q.halted = true
    · simp [arithmeticStep, hh]
    · cases hp : p[q.pc]? with
      | none => simp [arithmeticStep, hh, hp]
      | some ins =>
        have hm := List.mem_of_getElem? hp
        have hn := hN ins hm
        have hr := hR ins hm
        cases ins <;> simp [naturalDestination, realDestination] at hn hr <;>
          simp [arithmeticStep, hh, hp, Function.update_apply, Ne.symm]
        all_goals aesop
  induction ticks with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(hStep _).1.trans ih.1, (hStep _).2.trans ih.2⟩

private theorem exactOutputHead_eq (i : ℕ) : exactOutputHead i = 3 * i + 1 := by
  unfold exactOutputHead
  omega

private def swapDeleteIndex (len slot i : ℕ) : ℕ :=
  if i = slot then len - 1 else i

private theorem swapDeleteIndex_in_range {len slot i : ℕ} (h : slot < len) (hi : i < len - 1) :
    swapDeleteIndex len slot i < len ∧ swapDeleteIndex len slot i ≠ slot := by
  unfold swapDeleteIndex
  split <;> omega

private theorem swapDeleteIndex_injective {len slot i j : ℕ}
    (hi : i < len - 1) (hj : j < len - 1)
    (h : swapDeleteIndex len slot i = swapDeleteIndex len slot j) : i = j := by
  unfold swapDeleteIndex at h
  split at h <;> split at h <;> omega

private theorem swapDeleteIndex_surjective {len slot j : ℕ}
    (hslot : slot < len) (hj : j < len) (hne : j ≠ slot) :
    ∃ i < len - 1, swapDeleteIndex len slot i = j := by
  by_cases hj' : j = len - 1
  · exact ⟨slot, by omega, by simp [swapDeleteIndex, hj']⟩
  · exact ⟨j, by omega, by simp [swapDeleteIndex, hne]⟩

theorem ledgerOwnerPointer_correct (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false) :
    let t := (arithmeticStep ledgerOwnerPointerCode)^[4*s.nr 2+13] s
    t.pc = 16 ∧ t.halted = false ∧
      t.nr 4 = ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nr 0) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → t.nr j = s.nr j) := by
  let f := arithmeticStep ledgerOwnerPointerCode
  let ticks := 4*s.nr 2+6
  let logical := s.nr 56+8*s.nr 0+3
  let u : ArithmeticState := {s with pc := 0,nr := Function.update (Function.update s.nr 8 3) 0 logical}
  have setup : f^[6] s = shiftPC 6 u := by
    simp [f,ledgerOwnerPointerCode,ownerAddressInput,u,logical,shiftPC,arithmeticStep,
      Function.iterate_succ_apply',hp,hl]
    funext j
    by_cases j0 : j = 0 <;> by_cases j8 : j = 8 <;> simp [j0,j8] <;> ring
  let v := (arithmeticStep contextAddressCode)^[ticks] u
  have bits : u.nr 2 = s.nr 2 := by simp [u]
  obtain ⟨pos,live,addr,hn,hr,_,rr⟩ := output_contextAddressCode_correct [] u rfl hl
  simp only [List.append_nil,bits] at pos live addr hn hr rr
  change v.pc = 9 at pos
  change v.halted = false at live
  change v.nr 4 = contextAddress (s.nr 2) (u.nr 1) (u.nr 0) at addr
  have reg (j : ℕ) (hj : j < 3 ∨ 7 ≤ j) : v.nr j = u.nr j := by
    simpa only [bits] using (output_contextAddressCode_registers u (4*u.nr 2+6) j hj).1
  have result : v.nr 4 - v.nr 1 = ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nr 0) := by
    rw [addr,reg 1 (by omega)]
    simp [ledgerOwnerAddress,contextAddress,u,logical]
  have run := output_relocateBranch_liveRun ownerAddressInput contextAddressCode [.natSub 4 4 1] u ticks live
  change f^[ticks] (shiftPC 6 u) = shiftPC 6 v at run
  have finish : f (shiftPC 6 v) =
      {v with
        pc := 16
        nr := Function.update v.nr 4 (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nr 0))} := by
    have last : ledgerOwnerPointerCode[15]? = some (.natSub 4 4 1) := rfl
    simp [f,arithmeticStep,shiftPC,pos,live,last,result]
  change let t := f^[4*s.nr 2+13] s; _
  dsimp only
  rw [show 4*s.nr 2+13 = 1+(ticks+6) by omega,
    Function.iterate_add_apply f 1 (ticks+6),Function.iterate_add_apply f ticks 6,
    Function.iterate_one,setup,run,finish]
  refine ⟨rfl,live,by simp,hn,hr,rr,?_⟩
  intro j safe
  change Function.update v.nr 4 _ j = _
  rw [Function.update_of_ne (by omega : j ≠ 4),reg j (by omega)]
  simp [u,Function.update_of_ne (by omega : j ≠ 0), Function.update_of_ne (by omega : j ≠ 8)]




theorem appendLedgerOutputCode_length (base : ℕ) : (appendLedgerOutputCode base).length = 50 := rfl
theorem eraseLedgerOutputCode_length (base : ℕ) : (eraseLedgerOutputCode base).length = 77 := rfl

theorem appendLedgerOutput_relocate (base : ℕ) :
    (appendLedgerOutputCode 0).map (relocateBranch base) = appendLedgerOutputCode base := by
  have unchanged : (packedRowInput ++ scratchPackedInsert ++ [ArithmeticInstruction.natLoad 0 64]).map
      (relocateBranch base) = packedRowInput ++ scratchPackedInsert ++ [.natLoad 0 64] := rfl
  have links : linkLedgerRowCode.map (relocateBranch base) = linkLedgerRowCode := rfl
  simp only [appendLedgerOutputCode,placeCode,List.map_append,List.map_map,Nat.zero_add,
    Function.comp_def,output_relocateBranch_add,unchanged,links,List.map_cons,List.map_nil,Nat.add_assoc] <;>
    (simp only [relocateBranch]; rfl)

theorem eraseLedgerOutput_relocate (base : ℕ) :
    (eraseLedgerOutputCode 0).map (relocateBranch base) = eraseLedgerOutputCode base := by
  have packed : scratchPackedDelete.map (relocateBranch base) = scratchPackedDelete := rfl
  have links : unlinkLedgerRowCode.map (relocateBranch base) = unlinkLedgerRowCode := rfl
  simp only [eraseLedgerOutputCode,eraseLedgerPrepareCode,placeCode,List.map_append,List.map_map,
    List.length_append,List.length_map,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_assoc,
    Function.comp_def,output_relocateBranch_add,packed,links,List.map_cons,List.map_nil] <;>
    (simp only [relocateBranch]; rfl)

theorem eraseLedgerOutput_controls (s : ArithmeticState) (ticks j : ℕ)
    (safe : j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61] : List ℕ)) :
    ((arithmeticStep (eraseLedgerOutputCode 0))^[ticks] s).nr j = s.nr j := by
  have checked : ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61] : List ℕ).all
      (fun r => (eraseLedgerOutputCode 0).all (fun op => decide (naturalDestination op ≠ some r ∧
        realDestination op ≠ some r))) = true := by decide
  have certificate := List.all_eq_true.mp checked j safe
  have destinations (op : ArithmeticInstruction) (member : op ∈ eraseLedgerOutputCode 0) :=
    of_decide_eq_true (List.all_eq_true.mp certificate op member)
  exact (arithmeticRun_preserves_register ticks
    (fun op h => (destinations op h).1) (fun op h => (destinations op h).2)).1

theorem appendLedgerOutput_controls (s : ArithmeticState) (ticks j : ℕ)
    (safe : j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61] : List ℕ)) :
    ((arithmeticStep (appendLedgerOutputCode 0))^[ticks] s).nr j = s.nr j := by
  have checked : ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61] : List ℕ).all
      (fun r => (appendLedgerOutputCode 0).all (fun op => decide (naturalDestination op ≠ some r ∧
        realDestination op ≠ some r))) = true := by decide
  have certificate := List.all_eq_true.mp checked j safe
  have destinations (op : ArithmeticInstruction) (member : op ∈ appendLedgerOutputCode 0) :=
    of_decide_eq_true (List.all_eq_true.mp certificate op member)
  exact (arithmeticRun_preserves_register ticks
    (fun op h => (destinations op h).1) (fun op h => (destinations op h).2)).1

private theorem eraseLedgerPrepare_correct (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false) :
    let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm (s.nr 44))
    let last := ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0)
    let t := (arithmeticStep (eraseLedgerPrepareCode 0))^[8*s.nr 2+34] s
    t.pc = 40 ∧ t.halted = false ∧ t.nr 64 = 0 ∧ t.nr 65 = 1 ∧
      t.nr 94 = s.nr 44 ∧ t.nr 96 = s.nm last ∧
      t.nm = Function.update s.nm owner (s.nm last) ∧ t.rm = s.rm ∧
      t.nr 44 = s.nr 44 ∧ t.nr 41 = s.nr 41 := by
  let before : List ArithmeticInstruction := [.natConst 64 0,.natConst 65 1,.natLoad 0 44]
  let middle : List ArithmeticInstruction := [.natAdd 50 4 64,.natLoad 0 64]
  let tail : List ArithmeticInstruction := [.natLoad 96 4,.natStore 50 96,.natAdd 94 44 64]
  let pre := before ++ placeCode 3 ledgerOwnerPointerCode ++ middle
  let f := arithmeticStep (eraseLedgerPrepareCode 0)
  let ticks := 4*s.nr 2+13
  let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm (s.nr 44))
  let last := ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0)
  let setup := Function.update (Function.update (Function.update s.nr 64 0) 65 1) 0 (s.nm (s.nr 44))
  let q : ArithmeticState := {s with pc := 0,nr := setup}
  have start : f^[3] s = shiftPC 3 q := by
    simp [f,eraseLedgerPrepareCode,arithmeticStep,Function.iterate_succ_apply',hp,hl,q,setup,shiftPC]
  let r := (arithmeticStep ledgerOwnerPointerCode)^[ticks] q
  obtain ⟨rPc,rLive,rAddr,rNat,rReal,_,rRegs⟩ := ledgerOwnerPointer_correct q rfl hl
  simp only [show q.nr 2 = s.nr 2 from rfl] at rPc rLive rAddr rNat rReal rRegs
  change r.pc = 16 at rPc
  change r.halted = false at rLive
  have selected : r.nr 4 = owner := by
    change r.nr 4 = _ at rAddr
    rw [rAddr] <;> simp [q,setup,owner]
  have keepR (i : ℕ) (h : i = 1 ∨ i = 2 ∨ 8 < i) (ne64 : i ≠ 64) (ne65 : i ≠ 65) : r.nr i = s.nr i := by
    have ni : i ≠ 0 := by omega
    rw [rRegs i h]
    simp [q,setup,ne64,ne65,ni]
  have rzero : r.nr 64 = 0 := (rRegs 64 (by omega)).trans (by simp [q,setup])
  have rone : r.nr 65 = 1 := (rRegs 65 (by omega)).trans (by simp [q,setup])
  have calcOwner := output_relocateBranch_liveRun before ledgerOwnerPointerCode
    (middle ++ placeCode 21 ledgerOwnerPointerCode ++ tail) q ticks rLive
  have shape : before ++ ledgerOwnerPointerCode.map (relocateBranch before.length) ++
      (middle ++ placeCode 21 ledgerOwnerPointerCode ++ tail) = eraseLedgerPrepareCode 0 := rfl
  rw [shape] at calcOwner
  change f^[ticks] (shiftPC 3 q) = shiftPC 3 r at calcOwner
  let v : ArithmeticState := {r with pc := 0,nr := Function.update (Function.update r.nr 50 owner) 0 (s.nm 0)}
  have setTail : f^[2] (shiftPC 3 r) = shiftPC 21 v := by
    have g0 : (eraseLedgerPrepareCode 0)[19]? = some (.natAdd 50 4 64) := rfl
    have g1 : (eraseLedgerPrepareCode 0)[20]? = some (.natLoad 0 64) := rfl
    change r.nm = s.nm at rNat
    simp [f,v,shiftPC,rPc,rLive,selected,rzero,rNat,g0,g1,arithmeticStep,Function.iterate_succ_apply']
  let w := (arithmeticStep ledgerOwnerPointerCode)^[ticks] v
  have vbit : v.nr 2 = s.nr 2 := keepR 2 (by omega) (by decide) (by decide)
  obtain ⟨wPc,wLive,wAddr,wNat,wReal,_,wRegs⟩ := ledgerOwnerPointer_correct v rfl rLive
  simp only [vbit] at wPc wLive wAddr wNat wReal wRegs
  change w.pc = 16 at wPc
  change w.halted = false at wLive
  have tailAddr : w.nr 4 = last := by
    change w.nr 4 = _ at wAddr
    rw [wAddr]
    simp [v,keepR 56 (by omega) (by decide) (by decide),last]
  have tailCalc := output_relocateBranch_liveRun pre ledgerOwnerPointerCode tail v ticks wLive
  have pShape : pre ++ ledgerOwnerPointerCode.map (relocateBranch pre.length) ++ tail =
      eraseLedgerPrepareCode 0 := rfl
  rw [pShape] at tailCalc
  change f^[ticks] (shiftPC 21 v) = shiftPC 21 w at tailCalc
  have wKeep (i : ℕ) (hi : 8 < i) (ne : i ≠ 50) : w.nr i = r.nr i := by
    rw [wRegs i (by omega)]
    simp [v,ne,Function.update_of_ne (by omega : i ≠ 0)]
  have ownerStored : w.nr 50 = owner := (wRegs 50 (by omega)).trans (by simp [v])
  have physical : w.nm = s.nm := wNat.trans rNat
  have real : w.rm = s.rm := wReal.trans rReal
  have writes : f^[3] (shiftPC 21 w) = {w with
      pc := 40
      nm := Function.update s.nm owner (s.nm last)
      nr := Function.update (Function.update w.nr 96 (s.nm last)) 94 (s.nr 44)} := by
    have g0 : (eraseLedgerPrepareCode 0)[37]? = some (.natLoad 96 4) := rfl
    have g1 : (eraseLedgerPrepareCode 0)[38]? = some (.natStore 50 96) := rfl
    have g2 : (eraseLedgerPrepareCode 0)[39]? = some (.natAdd 94 44 64) := rfl
    simp [f,shiftPC,wPc,wLive,tailAddr,physical,ownerStored,g0,g1,g2,arithmeticStep,
      Function.iterate_succ_apply',wKeep 44 (by omega) (by decide),wKeep 64 (by omega) (by decide),
      keepR 44 (by omega) (by decide) (by decide),rzero]
  change let t := f^[8*s.nr 2+34] s; _
  dsimp only
  rw [show 8*s.nr 2+34 = 3+(ticks+(2+(ticks+3))) by omega,
    Function.iterate_add_apply f 3,Function.iterate_add_apply f ticks,
    Function.iterate_add_apply f 2,Function.iterate_add_apply f ticks,start,calcOwner,setTail,tailCalc,writes]
  simp [wLive,real,owner,last,wKeep 64 (by omega) (by decide),wKeep 65 (by omega) (by decide),rzero,rone,
    wKeep 44 (by omega) (by decide),wKeep 41 (by omega) (by decide),
    keepR 44 (by omega) (by decide) (by decide),keepR 41 (by omega) (by decide) (by decide)]

theorem readOutput_of_natural_prefix {s t : ArithmeticState} (nat : ∀ i ≤ 3*s.nm 0, t.nm i = s.nm i)
    (real : t.rm = s.rm) : readOutput t = readOutput s := by
  unfold readOutput
  rw [nat 0 (by omega)]
  apply List.map_congr_left
  intro i h
  have bound := List.mem_range.mp h
  simp [nat (3*i+1) (by omega),nat (3*i+2) (by omega),nat (3*i+3) (by omega),real]

theorem linkLedgerRow_readOutput (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false)
    (node : 3*s.nm 0 < s.nr 44) (head : 3*s.nm 0 < s.nr 45)
    (next : 3*s.nm 0 < s.nm (s.nr 45+s.nr 41)) :
    readOutput ((arithmeticStep linkLedgerRowCode)^[10] s) = readOutput s := by
  obtain ⟨_,_,real,_,nat,_⟩ := output_linkLedgerRow_correct s pc live
  refine readOutput_of_natural_prefix (fun i hi => ?_) real
  rw [nat]
  repeat rw [Function.update_of_ne (by omega)]

theorem unlinkLedgerRow_readOutput (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false)
    (prev : 3*s.nm 0 < s.nm (s.nr 44+s.nr 41+s.nr 41))
    (next : 3*s.nm 0 < s.nm (s.nr 44+s.nr 41)) :
    readOutput ((arithmeticStep unlinkLedgerRowCode)^[9] s) = readOutput s := by
  obtain ⟨_,_,real,_,nat,_⟩ := output_unlinkLedgerRow_correct s pc live
  refine readOutput_of_natural_prefix (fun i hi => ?_) real
  rw [nat]
  repeat rw [Function.update_of_ne (by omega)]


set_option maxHeartbeats 850000 in
/-- The emitted insertion appends exactly the cached edge. The reverse
pointer and the piece list occupy cells above the visible output. -/
theorem appendLedgerOutput_readOutput (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    (room : 3*(s.nm 0+1) < s.nr 56)
    (head : s.nr 56 ≤ s.nr 45) (node : s.nr 56 ≤ s.nr 44)
    (next : s.nr 56 ≤ s.nm (s.nr 45+s.nr 41))
    (headDistinct : s.nr 45+s.nr 41 ≠ s.nr 44)
    (headOwner : s.nr 45+s.nr 41 ≠ ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0+1)) :
    let t := (arithmeticStep (appendLedgerOutputCode 0))^[4*s.nr 2+47] s
    let p := s.nr 44
    let h := s.nr 45
    let d := s.nr 41
    let neighbor := s.nm (h+d)
    let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0+1)
    let positions := Function.update (Function.update s.nm p (s.nm 0+1)) owner p
    let links := Function.update (Function.update (Function.update (Function.update
      positions (p+d) neighbor) (p+d+d) h) (h+d) p) (neighbor+d+d) p
    readOutput t = readOutput s ++ [cachedRow s] ∧ t.pc = 50 ∧ t.halted = false ∧
    (∀ a, 3*(s.nm 0+1) < a → t.nm a = links a ∧ t.rm a = s.rm a) := by
  let f := arithmeticStep (appendLedgerOutputCode 0)
  let p := packedRowInput ++ scratchPackedInsert ++ [.natLoad 0 64]
  let rest := placeCode 23 ledgerOwnerPointerCode ++ [.natStore 4 44] ++ linkLedgerRowCode
  have shape : appendLedgerOutputCode 0 =
      packedRowInput ++ (scratchPackedInsert ++ ([.natLoad 0 64] ++ rest)) := by
    change p ++ rest = _
    simp only [p,List.append_assoc]
  let u := (arithmeticStep packedRowInput)^[8] s
  let q := {u with pc := 0}
  have input : u.halted = false ∧ u.pc = 8 ∧ u.nm = s.nm ∧ u.rm = s.rm ∧
      u.nr 64 = 0 ∧ u.nr 65 = 1 ∧ u.nr 67 = s.nr 13 ∧ u.nr 72 = s.nr 14 ∧ u.nr 73 = s.nr 15 ∧
      u.rr 64 = s.rr 13 ∧ u.nr 94 = s.nr 44 ∧ ∀ i < 64, u.nr i = s.nr i := by
    simp [u,packedRowInput,arithmeticStep,Function.iterate_succ_apply',hp,hl]
    intro i hi
    simp [Function.update_of_ne (by omega : i ≠ 64),Function.update_of_ne (by omega : i ≠ 65),
      Function.update_of_ne (by omega : i ≠ 67),Function.update_of_ne (by omega : i ≠ 72),
      Function.update_of_ne (by omega : i ≠ 73),Function.update_of_ne (by omega : i ≠ 94)]
  obtain ⟨ul,up,un,ur,zero,one,id,uLabel,vLabel,wgt,dict,low⟩ := input
  have runInit := output_relocateBranch_liveRun [] packedRowInput (scratchPackedInsert ++ [.natLoad 0 64] ++ rest)
    s 8 ul
  have init : f^[8] s = shiftPC 8 q := by
    have endState : shiftPC 8 q = u := by
      change {u with pc := 8} = u
      rw [← up]
    rw [endState]
    simp only [List.nil_append,List.length_nil,
      show packedRowInput.map (relocateBranch 0) = packedRowInput from rfl,
      List.append_assoc scratchPackedInsert [.natLoad 0 64], ← shape,
      shiftPC,Nat.zero_add] at runInit
    exact runInit
  let v := (arithmeticStep scratchPackedInsert)^[14] q
  have outside : 3*(q.nm 0+1) < q.nr 94 := by change 3*(u.nm 0+1) < u.nr 94; rw [un,dict]; omega
  have packed := output_schedulerPackedInsert_correct (packedView q) rfl ul zero one
  have projected := output_scratchPackedInsert_projects q
  change packedView v = _ at projected
  rw [← projected] at packed
  obtain ⟨vp,vl,nat,vr⟩ := packed
  change v.pc = 14 at vp
  change v.halted = false at vl
  have visible : readOutput v = readOutput s ++ [cachedRow s] := by
    have put := output_scratchPackedInsert_readOutput q rfl ul zero one outside
    have old : readOutput q = readOutput s := by simp [readOutput,q,un,ur]
    rw [old] at put
    exact put.trans (by simp [q,id,uLabel,vLabel,wgt,cachedRow])
  have length : v.nm 0 = s.nm 0+1 := by
    have sizes := congrArg List.length visible
    simpa [readOutput] using sizes
  have around (i : ℕ) (hi : i < 64) : v.nr i = s.nr i :=
    (output_scratchPacked_preservesCoordinator q false i hi).1.trans (low i hi)
  have headNext : v.nm (s.nr 45+s.nr 41) = s.nm (s.nr 45+s.nr 41) := by
    change v.nm = _ at nat
    rw [nat]
    change Function.update (Function.update (Function.update (Function.update (Function.update
      q.nm (exactOutputHead (q.nm 0)) (q.nr 67)) (exactOutputHead (q.nm 0)+1) (q.nr 72))
        (exactOutputHead (q.nm 0)+1+1) (q.nr 73)) (q.nr 94) (q.nm 0+1)) 0 (q.nm 0+1)
          (s.nr 45+s.nr 41) = _
    change q.nm = s.nm at un
    change q.nr 94 = s.nr 44 at dict
    rw [un,dict,exactOutputHead_eq]
    repeat rw [Function.update_of_ne (by omega)]
  have runInsert := output_relocateBranch_liveRun packedRowInput scratchPackedInsert ([.natLoad 0 64] ++ rest) q 14 vl
  have inserted : f^[14] (shiftPC 8 q) = shiftPC 8 v := by
    rw [show f = arithmeticStep (packedRowInput ++ (scratchPackedInsert ++ ([.natLoad 0 64] ++ rest))) by
      exact congrArg arithmeticStep shape]
    simpa only [show packedRowInput.length = 8 from rfl,
      show scratchPackedInsert.map (relocateBranch 8) = scratchPackedInsert from rfl,List.append_assoc,v] using runInsert
  let pstate : ArithmeticState := {v with pc := 0,nr := Function.update v.nr 0 (s.nm 0+1)}
  have load : f (shiftPC 8 v) = shiftPC 23 pstate := by
    have fetched : (appendLedgerOutputCode 0)[22]? = some (.natLoad 0 64) := rfl
    have z : v.nr 64 = 0 := by
      have h := congrArg (fun a : ArithmeticState => a.nr 0) projected
      change v.nr 64 = ((arithmeticStep schedulerPackedInsert)^[14] (packedView q)).nr 0 at h
      rw [h]
      simp [packedView,schedulerPackedInsert,packedWeightedInsert,arithmeticStep,
        Function.iterate_succ_apply',zero,one,q,ul]
    simp [f,arithmeticStep,shiftPC,vp,vl,fetched,pstate,length,z]
  let addressTime := 4*s.nr 2+13
  let located := (arithmeticStep ledgerOwnerPointerCode)^[addressTime] pstate
  have bits : pstate.nr 2 = s.nr 2 := by simp [pstate,around 2 (by decide)]
  obtain ⟨pos,live,addr,nm,rm,rr,regs⟩ := ledgerOwnerPointer_correct pstate rfl vl
  simp only [bits] at pos live addr nm rm rr regs
  change located.pc = 16 at pos
  change located.halted = false at live
  have reg (j : ℕ) (safe : j = 1 ∨ j = 2 ∨ 8 < j) (low : j < 64) :
      located.nr j = s.nr j := by
    rw [regs j safe]
    have ne : j ≠ 0 := by omega
    simp [pstate,ne,around j low]
  let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0+1)
  have atOwner : located.nr 4 = owner := by
    change located.nr 4 = _ at addr
    rw [addr]
    simp [pstate,around 56 (by decide),owner]
  have linkedAddress := output_relocateBranch_liveRun p ledgerOwnerPointerCode
    ([.natStore 4 44] ++ linkLedgerRowCode) pstate addressTime live
  change f^[addressTime] (shiftPC 23 pstate) = shiftPC 23 located at linkedAddress
  let ready : ArithmeticState := {located with pc := 0,nm := Function.update located.nm owner (s.nr 44)}
  have record : f (shiftPC 23 located) = shiftPC 40 ready := by
    have fetched : (appendLedgerOutputCode 0)[39]? = some (.natStore 4 44) := rfl
    simp [f,arithmeticStep,shiftPC,pos,live,fetched,atOwner,ready,reg 44 (by omega) (by decide)]
  have ownerHigh : s.nr 56 ≤ owner := output_ledger_address_outside_io (by omega)
  have natural : ready.nm = Function.update v.nm owner (s.nr 44) := by
    change located.nm = v.nm at nm
    change Function.update located.nm owner (s.nr 44) = _
    rw [nm]
  have real : ready.rm = v.rm := by exact rm
  have finalHeight : ready.nm 0 = s.nm 0+1 := by
    rw [natural,Function.update_of_ne (by omega : 0 ≠ owner),length]
  have graph : readOutput ready = readOutput v := by
    apply readOutput_of_natural_prefix _ real
    intro j hj
    rw [natural,Function.update_of_ne (by omega)]
  have endNode : 3*ready.nm 0 < ready.nr 44 := by
    rw [finalHeight,reg 44 (by omega) (by decide)]
    omega
  have endHead : 3*ready.nm 0 < ready.nr 45 := by
    rw [finalHeight,reg 45 (by omega) (by decide)]
    omega
  have endNext : 3*ready.nm 0 < ready.nm (ready.nr 45+ready.nr 41) := by
    rw [finalHeight,reg 45 (by omega) (by decide),reg 41 (by omega) (by decide),
      natural,Function.update_of_ne headOwner,headNext]
    omega
  have result := linkLedgerRow_readOutput ready rfl live endNode endHead endNext
  obtain ⟨finalPC,stillLive,finalR,_,finalN,_⟩ := output_linkLedgerRow_correct ready rfl live
  let beforeLink := p ++ placeCode 23 ledgerOwnerPointerCode ++ [.natStore 4 44]
  have finish := output_relocateBranch_liveRun beforeLink linkLedgerRowCode [] ready 10 stillLive
  change f^[10] (shiftPC 40 ready) = shiftPC 40 ((arithmeticStep linkLedgerRowCode)^[10] ready) at finish
  dsimp only
  rw [show 4*s.nr 2+47 = 10+(1+(addressTime+(1+(14+8)))) by omega,
    Function.iterate_add_apply f 10 (1+(addressTime+(1+(14+8)))),
    Function.iterate_add_apply f 1 (addressTime+(1+(14+8))),
    Function.iterate_add_apply f addressTime (1+(14+8)),
    Function.iterate_add_apply f 1 (14+8),Function.iterate_add_apply f 14 8,
    Function.iterate_one,init,inserted,load,linkedAddress,record,finish]
  refine ⟨result.trans (graph.trans visible),congrArg (40+·) finalPC,stillLive,?_⟩
  have headEqual : ready.nm (ready.nr 45+ready.nr 41) = s.nm (s.nr 45+s.nr 41) := by
    rw [reg 45 (by omega) (by decide),reg 41 (by omega) (by decide),natural,
      Function.update_of_ne headOwner,headNext]
  have highNat (a : ℕ) (ha : 3*(s.nm 0+1) < a) :
      v.nm a = Function.update s.nm (s.nr 44) (s.nm 0+1) a := by
    change v.nm = _ at nat
    rw [nat]
    simp only [packedView,q,un,dict,exactOutputHead_eq]
    rw [Function.update_of_ne (by omega : a ≠ 0)]
    by_cases eq : a = s.nr 44
    · simp [eq]
    · simp [eq,Function.update_of_ne (by omega : a ≠ 3*s.nm 0+1),
        Function.update_of_ne (by omega : a ≠ 3*s.nm 0+1+1),
        Function.update_of_ne (by omega : a ≠ 3*s.nm 0+1+1+1)]
  intro a ha
  constructor
  · have readyReg (j : ℕ) (safe : 8 < j) (low : j < 64) : ready.nr j = s.nr j := reg j (by omega) low
    change ((arithmeticStep linkLedgerRowCode)^[10] ready).nm a = _
    rw [finalN,headEqual,readyReg 44 (by decide) (by decide),readyReg 45 (by decide) (by decide),
      readyReg 41 (by decide) (by decide),natural]
    simp only [Function.update_apply,highNat a ha] <;> rfl
  · simp only [shiftPC,finalR,real]
    change v.rm = _ at vr
    rw [vr]
    simp [packedView,q,un,ur,Function.update_of_ne (by omega : a ≠ s.nm 0)]

/-- Once the owner of the moved row is known, the packed deletion and
the unlink operation agree with swap deletion of the visible output. -/
private theorem eraseLedgerTail_readOutput (s : ArithmeticState) (hp : s.pc = 0)
    (live : s.halted = false) (zero : s.nr 64 = 0) (one : s.nr 65 = 1)
    (victim : s.nr 94 = s.nr 44) (slot : ℕ) (position : s.nm (s.nr 94) = slot+1)
    (inside : slot < s.nm 0) (highVictim : 3*s.nm 0 < s.nr 94) (highTail : 3*s.nm 0 < s.nr 96)
    (nextDistinct : s.nr 44+s.nr 41 ≠ s.nr 94 ∧ s.nr 44+s.nr 41 ≠ s.nr 96)
    (prevDistinct : s.nr 44+s.nr 41+s.nr 41 ≠ s.nr 94 ∧ s.nr 44+s.nr 41+s.nr 41 ≠ s.nr 96)
    (nextHigh : 3*s.nm 0 < s.nm (s.nr 44+s.nr 41))
    (prevHigh : 3*s.nm 0 < s.nm (s.nr 44+s.nr 41+s.nr 41)) :
    let t := (arithmeticStep (scratchPackedDelete ++ unlinkLedgerRowCode))^[37] s
    let d := s.nr 41
    let next := s.nm (s.nr 44+d)
    let prev := s.nm (s.nr 44+d+d)
    let positions := Function.update (Function.update s.nm (s.nr 96) (slot+1)) (s.nr 94) 0
    let links := Function.update (Function.update positions (prev+d) next) (next+d+d) prev
    t.halted = false ∧ (readOutput t).length = s.nm 0-1 ∧
    (∀ i < s.nm 0-1, (readOutput t)[i]? = (readOutput s)[if i = slot then s.nm 0-1 else i]?) ∧
    t.pc = 37 ∧ (∀ a, 3*s.nm 0 < a → t.nm a = links a ∧ t.rm a = s.rm a) := by
  let q := (arithmeticStep scratchPackedDelete)^[28] s
  let ready : ArithmeticState := {q with pc := 0}
  have packed := output_schedulerPackedDelete_correct (packedView s) hp live zero one
  rw [← output_scratchPackedDelete_projects s] at packed
  obtain ⟨qpc,qlive,natural,real⟩ := packed
  change q.pc = 28 at qpc
  change q.halted = false at qlive
  change q.nm = _ at natural
  have qsize : q.nm 0 = s.nm 0-1 := by
    rw [natural]
    simp [packedView,Function.update_of_ne (by omega : 0 ≠ s.nr 94)]
  have high (i : ℕ) (above : 3*s.nm 0 < i) (notVictim : i ≠ s.nr 94) (notTail : i ≠ s.nr 96) :
      q.nm i = s.nm i := by
    rw [natural]
    simp only [packedView] at *
    rw [position,exactOutputHead_eq]
    repeat rw [Function.update_of_ne (by omega)]
  have reg (j : ℕ) (hj : j < 64) : q.nr j = s.nr j := (output_scratchPacked_preservesCoordinator s true j hj).1
  have readyReg (j : ℕ) (hj : j < 64) : ready.nr j = s.nr j := reg j hj
  have nextEq : ready.nm (ready.nr 44+ready.nr 41) = s.nm (s.nr 44+s.nr 41) := by
    change q.nm (q.nr 44+q.nr 41) = _
    rw [reg 44 (by decide),reg 41 (by decide),high _ (by omega) nextDistinct.1 nextDistinct.2]
  have prevEq : ready.nm (ready.nr 44+ready.nr 41+ready.nr 41) = s.nm (s.nr 44+s.nr 41+s.nr 41) := by
    change q.nm (q.nr 44+q.nr 41+q.nr 41) = _
    rw [reg 44 (by decide),reg 41 (by decide),high _ (by omega) prevDistinct.1 prevDistinct.2]
  have next : 3*ready.nm 0 < ready.nm (ready.nr 44+ready.nr 41) := by
    rw [show ready.nm 0 = s.nm 0-1 from qsize,nextEq]
    omega
  have prev : 3*ready.nm 0 < ready.nm (ready.nr 44+ready.nr 41+ready.nr 41) := by
    rw [show ready.nm 0 = s.nm 0-1 from qsize,prevEq]
    omega
  have first := output_relocateBranch_liveRun [] scratchPackedDelete unlinkLedgerRowCode s 28 qlive
  have shape : scratchPackedDelete.map (relocateBranch 0) = scratchPackedDelete := rfl
  simp only [List.nil_append,List.length_nil,shape,shiftPC,Nat.zero_add] at first
  have result := unlinkLedgerRow_readOutput ready rfl qlive prev next
  obtain ⟨endPC,liveResult,endReal,_,endNat,_⟩ := output_unlinkLedgerRow_correct ready rfl qlive
  have last := output_relocateBranch_liveRun scratchPackedDelete unlinkLedgerRowCode [] ready 9
    liveResult
  have code : unlinkLedgerRowCode.map (relocateBranch scratchPackedDelete.length) = unlinkLedgerRowCode := rfl
  have resume : shiftPC scratchPackedDelete.length ready = q := by
    simp [ready,shiftPC,show scratchPackedDelete.length = 28 from rfl,← qpc]
  rw [code,List.append_nil,resume] at last
  have preserved : readOutput (shiftPC scratchPackedDelete.length ((arithmeticStep unlinkLedgerRowCode)^[9] ready)) =
      readOutput q := result
  dsimp only
  rw [show (37 : ℕ) = 9+28 by decide,Function.iterate_add_apply,first,last,preserved]
  obtain ⟨height,output⟩ := output_scratchPackedDelete_readOutput s hp live zero one slot position inside highVictim highTail
  refine ⟨liveResult,height,output,congrArg (28+·) endPC,?_⟩
  have positions (a : ℕ) (ha : 3*s.nm 0 < a) :
      ready.nm a = Function.update (Function.update s.nm (s.nr 96) (slot+1)) (s.nr 94) 0 a := by
    change q.nm a = _
    rw [natural]
    have rowBound : slot+1 ≤ s.nm 0 := by omega
    simp [packedView,position,exactOutputHead_eq,Function.update_apply,show a ≠ 0 by omega,
      show a ≠ 3*slot+1 by omega,show a ≠ 3*slot+1+1 by omega,show a ≠ 3*slot+1+1+1 by omega]
  intro a ha
  constructor
  · change ((arithmeticStep unlinkLedgerRowCode)^[9] ready).nm a = _
    rw [endNat,nextEq,prevEq,readyReg 41 (by decide)]
    simp only [Function.update_apply,positions a ha]
  · simp only [shiftPC,endReal]
    change q.rm a = _
    change q.rm = _ at real
    rw [real]
    simp [packedView,position,Function.update_of_ne (by omega : a ≠ slot)]

set_option maxHeartbeats 850000 in
theorem eraseLedgerOutput_readOutput (s : ArithmeticState) (hp : s.pc = 0) (live : s.halted = false)
    (slot : ℕ) (position : s.nm (s.nr 44) = slot+1) (inside : slot < s.nm 0)
    (room : 3*s.nm 0 < s.nr 56) (victimHigh : s.nr 56 ≤ s.nr 44)
    (tailHigh : s.nr 56 ≤ s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0)))
    (nextHigh : 3*s.nm 0 < s.nm (s.nr 44+s.nr 41))
    (prevHigh : 3*s.nm 0 < s.nm (s.nr 44+s.nr 41+s.nr 41))
    (disjoint : let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56) (slot+1)
      let tailNode := s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0))
      owner ≠ s.nr 44 ∧ s.nr 44+s.nr 41 ≠ owner ∧ s.nr 44+s.nr 41+s.nr 41 ≠ owner ∧
      s.nr 44+s.nr 41 ≠ s.nr 44 ∧ s.nr 44+s.nr 41+s.nr 41 ≠ s.nr 44 ∧
      s.nr 44+s.nr 41 ≠ tailNode ∧ s.nr 44+s.nr 41+s.nr 41 ≠ tailNode) :
    let t := (arithmeticStep (eraseLedgerOutputCode 0))^[8*s.nr 2+71] s
    let d := s.nr 41
    let next := s.nm (s.nr 44+d)
    let prev := s.nm (s.nr 44+d+d)
    let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56) (slot+1)
    let tailNode := s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0))
    let positions := Function.update (Function.update (Function.update s.nm owner tailNode) tailNode (slot+1)) (s.nr 44) 0
    let links := Function.update (Function.update positions (prev+d) next) (next+d+d) prev
    t.halted = false ∧ (readOutput t).length = s.nm 0-1 ∧
    (∀ i < s.nm 0-1, (readOutput t)[i]? = (readOutput s)[if i = slot then s.nm 0-1 else i]?) ∧
    t.pc = 77 ∧ (∀ a, 3*s.nm 0 < a → t.nm a = links a ∧ t.rm a = s.rm a) := by
  let prep := eraseLedgerPrepareCode 0
  let tail := scratchPackedDelete ++ unlinkLedgerRowCode
  let ticks := 8*s.nr 2+34
  let p := (arithmeticStep prep)^[ticks] s
  let q : ArithmeticState := {p with pc := 0}
  obtain ⟨pc,hl,z,o,victim,tailNode,nat,real,link,step⟩ := eraseLedgerPrepare_correct s hp live
  change p.halted = false at hl
  change p.pc = 40 at pc
  let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56) (slot+1)
  have saved : q.nm = Function.update s.nm owner (s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0))) := by
    change p.nm = _
    rw [nat,position]
  have ownerHigh : s.nr 56 ≤ owner := output_ledger_address_outside_io (by omega)
  have count : q.nm 0 = s.nm 0 := by rw [saved,Function.update_of_ne (by omega)]
  have before : readOutput q = readOutput s := by
    apply readOutput_of_natural_prefix _ real
    intro i hi
    rw [saved,Function.update_of_ne (by omega)]
  obtain ⟨d₀,d₁,d₂,d₃,d₄,d₅,d₆⟩ := disjoint
  have pos : q.nm (q.nr 94) = slot+1 := by
    change q.nm (p.nr 94) = _
    rw [victim,saved,Function.update_of_ne d₀.symm,position]
  have next : 3*q.nm 0 < q.nm (q.nr 44+q.nr 41) := by
    change 3*q.nm 0 < q.nm (p.nr 44+p.nr 41)
    rw [count,link,step,saved,Function.update_of_ne d₁]
    exact nextHigh
  have prev : 3*q.nm 0 < q.nm (q.nr 44+q.nr 41+q.nr 41) := by
    change 3*q.nm 0 < q.nm (p.nr 44+p.nr 41+p.nr 41)
    rw [count,link,step,saved,Function.update_of_ne d₂]
    exact prevHigh
  have endRun := eraseLedgerTail_readOutput q rfl hl z o (victim.trans link.symm) slot pos
    (count.symm ▸ inside) (by change 3*q.nm 0 < p.nr 94; rw [count,victim]; omega)
    (by change 3*q.nm 0 < p.nr 96; rw [count,tailNode]; omega)
    (by change p.nr 44+p.nr 41 ≠ p.nr 94 ∧ p.nr 44+p.nr 41 ≠ p.nr 96;
        rw [link,step,victim,tailNode]; exact ⟨d₃,d₅⟩)
    (by change p.nr 44+p.nr 41+p.nr 41 ≠ p.nr 94 ∧ p.nr 44+p.nr 41+p.nr 41 ≠ p.nr 96;
        rw [link,step,victim,tailNode]; exact ⟨d₄,d₆⟩) next prev
  have start := output_relocateBranch_liveRun [] prep tail s ticks hl
  have relocate (op : ArithmeticInstruction) : relocateBranch 0 op = op := by cases op <;> simp [relocateBranch]
  have prepShape : prep.map (relocateBranch 0) = prep := by
    have eq : prep.map (relocateBranch 0) = prep.map id := List.map_congr_left fun op _ => relocate op
    exact eq.trans (List.map_id prep)
  simp only [List.nil_append,List.length_nil,prepShape,shiftPC,Nat.zero_add] at start
  have finish := output_relocateBranch_liveRun prep tail [] q 37 endRun.1
  have tailShape : tail.map (relocateBranch prep.length) = tail := rfl
  have startQ : shiftPC prep.length q = p := by
    simp [shiftPC,q,show prep.length = 40 from rfl,← pc]
  rw [tailShape,List.append_nil,startQ] at finish
  have code : prep++tail = eraseLedgerOutputCode 0 := by simp [prep,tail,eraseLedgerOutputCode,List.append_assoc]
  rw [code] at start finish
  change (arithmeticStep (eraseLedgerOutputCode 0))^[ticks] s = p at start
  dsimp only
  rw [show 8*s.nr 2+71 = 37+ticks by omega,Function.iterate_add_apply,start,finish]
  obtain ⟨alive,height,snapshot,endPC,ledger⟩ := endRun
  let u := (arithmeticStep (scratchPackedDelete ++ unlinkLedgerRowCode))^[37] q
  have sameOutput : readOutput (shiftPC prep.length u) = readOutput u := rfl
  change List.length (readOutput u) = q.nm 0-1 at height
  change (∀ i < q.nm 0-1, (readOutput u)[i]? = (readOutput q)[if i = slot then q.nm 0-1 else i]?) at snapshot
  refine ⟨alive,?_,?_,?_,?_⟩
  · change (readOutput (shiftPC prep.length u)).length = _
    rw [sameOutput,← count]
    exact height
  · change ∀ i < s.nm 0-1, (readOutput (shiftPC prep.length u))[i]? = _
    rw [sameOutput,← before,← count]
    exact snapshot
  · exact congrArg (40+·) endPC
  · intro a ha
    have nextEq : q.nm (q.nr 44+q.nr 41) = s.nm (s.nr 44+s.nr 41) := by
      change q.nm (p.nr 44+p.nr 41) = _
      rw [link,step,saved,Function.update_of_ne d₁]
    have prevEq : q.nm (q.nr 44+q.nr 41+q.nr 41) = s.nm (s.nr 44+s.nr 41+s.nr 41) := by
      change q.nm (p.nr 44+p.nr 41+p.nr 41) = _
      rw [link,step,saved,Function.update_of_ne d₂]
    have qVictim : q.nr 94 = s.nr 44 := victim
    have qTail : q.nr 96 = s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0)) := tailNode
    have qStride : q.nr 41 = s.nr 41 := step
    have qReal : q.rm = s.rm := real
    have memory := ledger a (by rwa [count])
    rw [nextEq,prevEq,qVictim,qTail,qStride,saved,qReal] at memory
    exact memory




theorem LedgerPositions.empty (node : ℕ → Prop) (owner : ℕ → ℕ) (s : ArithmeticState)
    (count : s.nm 0 = 0) (zero : ∀ a, node a → s.nm a = 0) : LedgerPositions node owner s := by
  intro a i h
  simp [count,zero a h]

theorem LedgerPositions.insert {node : ℕ → Prop} {owner : ℕ → ℕ} {s t : ArithmeticState}
    {p : ℕ} (index : LedgerPositions node owner s) (fresh : s.nm p = 0)
    (count : t.nm 0 = s.nm 0+1)
    (existing : ∀ i < s.nm 0, t.nm (owner (i+1)) = s.nm (owner (i+1)))
    (new : t.nm (owner (s.nm 0+1)) = p)
    (position : ∀ a, node a → t.nm a = if a = p then s.nm 0+1 else s.nm a) : LedgerPositions node owner t := by
  intro a i h
  rw [count,position a h]
  by_cases old : i < s.nm 0
  · rw [existing i old]
    by_cases same : a = p
    · subst a
      have notOld : s.nm (owner (i+1)) ≠ p := by
        intro found
        have hit := (index p i h).mpr ⟨old,found⟩
        omega
      simp [notOld,show s.nm 0 ≠ i by omega]
    · simp only [if_neg same,show i < s.nm 0+1 by omega,true_and]
      simpa only [old,true_and] using index a i h
  · by_cases last : i = s.nm 0
    · subst i
      rw [new]
      by_cases same : a = p
      · simp [same]
      · have absent : s.nm a ≠ s.nm 0+1 := fun hit => (Nat.lt_irrefl _ ((index a (s.nm 0) h).mp hit).1)
        simp [same,Ne.symm same,absent]
    · have outside : ¬ i < s.nm 0+1 := by omega
      by_cases matchRow : a = p
      · simp [matchRow,Ne.symm last,outside]
      · have absent : s.nm a ≠ i+1 := fun hf => old ((index a i h).mp hf).1
        simp [matchRow,outside,absent]

theorem LedgerPositions.erase {node : ℕ → Prop} {owner : ℕ → ℕ} {s t : ArithmeticState}
    {p tail i : ℕ} (index : LedgerPositions node owner s) (victim : node p) (last : node tail)
    (inside : i < s.nm 0) (pIndex : s.nm p = i+1) (tailIndex : s.nm tail = s.nm 0)
    (count : t.nm 0 = s.nm 0-1)
    (owners : ∀ j < s.nm 0-1,
      t.nm (owner (j+1)) = if j = i then tail else s.nm (owner (j+1)))
    (positions : ∀ a, node a → t.nm a = if a = p then 0 else if a = tail then i+1 else s.nm a) :
    LedgerPositions node owner t := by
  intro a j h
  rw [positions a h,count]
  have oldOwner : s.nm (owner (i+1)) = p := ((index p i victim).mp pIndex).2
  have maxIndex : s.nm 0-1+1 = s.nm 0 := Nat.sub_add_cancel (by omega)
  have oldTail : s.nm (owner (s.nm 0-1+1)) = tail := ((index tail (s.nm 0-1) last).mp (by rw [tailIndex,maxIndex])).2
  by_cases hp : a = p
  · subst a
    have missing : ¬ (j < s.nm 0-1 ∧ t.nm (owner (j+1)) = p) := by
      rintro ⟨before,find⟩
      rw [owners j before] at find
      by_cases equal : j = i
      · have tailEq : tail = p := by simpa [equal] using find
        rw [tailEq,pIndex] at tailIndex
        omega
      · have eq := (index p j victim).mpr ⟨by omega,by simpa [equal] using find⟩
        omega
    simp [missing]
  · by_cases ht : a = tail
    · subst a
      have remains : i < s.nm 0-1 := by
        by_contra! atEnd
        have eq : i+1 = s.nm 0 := by omega
        exact hp (oldTail.symm.trans (by rw [maxIndex,← eq]; exact oldOwner))
      constructor
      · intro e
        have same : i = j := by simpa [hp] using e
        subst j
        exact ⟨remains, by rw [owners i remains]; simp⟩
      · rintro ⟨before,find⟩
        rw [owners j before] at find
        by_cases equal : j = i
        · simp [equal,hp]
        · have bad := (index tail j last).mpr ⟨by omega,by simpa [equal] using find⟩
          omega
    · simp only [if_neg hp,if_neg ht]
      constructor
      · intro found
        obtain ⟨inside',lookup⟩ := (index a j h).mp found
        have before : j < s.nm 0-1 := by
          by_contra! atEnd
          have eq : j = s.nm 0-1 := by omega
          rw [eq,oldTail] at lookup
          exact ht lookup.symm
        have diff : j ≠ i := by
          intro eq
          rw [eq,oldOwner] at lookup
          exact hp lookup.symm
        exact ⟨before,by rw [owners j before,if_neg diff]; exact lookup⟩
      · rintro ⟨before,found⟩
        rw [owners j before] at found
        have diff : j ≠ i := fun eq => ht (by simpa [eq] using found.symm)
        rw [if_neg diff] at found
        exact (index a j h).mpr ⟨by omega,found⟩

/-- The physical append preserves the inverse relationship between node
positions and packed owners while it installs the new row's links. -/
theorem appendLedgerOutput_positions (s : ArithmeticState) (hp : s.pc = 0) (live : s.halted = false)
    (room : 3*(s.nm 0+1) < s.nr 56) (stride : s.nr 41 = 8*2^s.nr 2)
    (node : LedgerNode (s.nr 2) (s.nr 56) (s.nr 44))
    (head : LedgerNode (s.nr 2) (s.nr 56) (s.nr 45))
    (next : LedgerNode (s.nr 2) (s.nr 56) (s.nm (s.nr 45+s.nr 41)))
    (fresh : s.nm (s.nr 44) = 0)
    (packed : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) s) :
    let t := (arithmeticStep (appendLedgerOutputCode 0))^[4*s.nr 2+47] s
    LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t := by
  let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
  let key := s.nr 44
  let sentinel := s.nr 45
  let d := s.nr 41
  let nextKey := s.nm (sentinel+d)
  have headNe : sentinel+d ≠ key := by
    simpa [d,stride] using (node.output_ne_link head (field := 1) (by decide) (by decide)).symm
  have ownerNe : sentinel+d ≠ owner (s.nm 0+1) := by
    simpa [d,stride,owner] using (head.output_owner_ne_link (field := 1) (s.nm 0+1)).symm
  obtain ⟨visible,_,_,banks⟩ := appendLedgerOutput_readOutput s hp live room head.output_above node.output_above next.output_above headNe ownerNe
  let t := (arithmeticStep (appendLedgerOutputCode 0))^[4*s.nr 2+47] s
  have height : t.nm 0 = s.nm 0+1 := by simpa [t,readOutput] using congrArg List.length visible
  have ownerAt (i : ℕ) : t.nm (owner i) = Function.update s.nm (owner (s.nm 0+1)) key (owner i) := by
    have above : s.nr 56 ≤ owner i := by
      unfold owner ledgerOwnerAddress
      exact output_ledger_address_outside_io (by omega)
    have one : owner i ≠ key+d := by simpa [owner,d,stride] using node.output_owner_ne_link (field := 1) i
    have two : owner i ≠ key+d+d := by simpa [owner,d,stride,Nat.two_mul,Nat.add_assoc] using node.output_owner_ne_link (field := 2) i
    have headLink : owner i ≠ sentinel+d := by simpa [owner,d,stride] using head.output_owner_ne_link (field := 1) i
    have back : owner i ≠ nextKey+d+d := by
      simpa [owner,nextKey,sentinel,d,stride,Nat.two_mul,Nat.add_assoc] using next.output_owner_ne_link (field := 2) i
    have write := (banks (owner i) (room.trans_le above)).1
    have keyNe : owner i ≠ key := (node.output_ne_owner i).symm
    rw [Function.update_of_ne back,Function.update_of_ne headLink,Function.update_of_ne two,
      Function.update_of_ne one] at write
    rw [Function.update_apply] at write ⊢
    change owner i ≠ s.nr 44 at keyNe
    rw [Function.update_of_ne keyNe] at write
    exact write
  apply LedgerPositions.insert packed fresh height
  · intro i hi
    change t.nm (owner (i+1)) = s.nm (owner (i+1))
    rw [ownerAt,Function.update_of_ne]
    intro collision
    have eq := output_ledgerOwnerAddress_injective (s.nr 2) (s.nr 56) collision
    omega
  · change t.nm (owner (s.nm 0+1)) = key
    rw [ownerAt,Function.update_self]
  · intro a aNode
    have one : a ≠ key+d := by simpa [d,stride] using aNode.output_ne_link node (field := 1) (by decide) (by decide)
    have two : a ≠ key+d+d := by simpa [d,stride,Nat.two_mul,Nat.add_assoc] using aNode.output_ne_link node (field := 2) (by decide) (by decide)
    have headLink : a ≠ sentinel+d := by simpa [d,stride] using aNode.output_ne_link head (field := 1) (by decide) (by decide)
    have back : a ≠ nextKey+d+d := by
      simpa [nextKey,sentinel,d,stride,Nat.two_mul,Nat.add_assoc] using aNode.output_ne_link next (field := 2) (by decide) (by decide)
    change t.nm a = _
    have write := (banks a (room.trans_le aNode.output_above)).1
    rw [Function.update_of_ne back,Function.update_of_ne headLink,Function.update_of_ne two,
      Function.update_of_ne one,Function.update_of_ne (aNode.output_ne_owner (s.nm 0+1))] at write
    simpa only [Function.update_apply] using write

/-- The swap-erasure moves the last row's owner to the hole. Its two
link writes are disjoint from every base position and owner cell. -/
theorem eraseLedgerOutput_positions (s : ArithmeticState) (hp : s.pc = 0) (live : s.halted = false)
    (slot : ℕ) (position : s.nm (s.nr 44) = slot+1) (inside : slot < s.nm 0)
    (room : 3*s.nm 0 < s.nr 56) (stride : s.nr 41 = 8*2^s.nr 2)
    (victim : LedgerNode (s.nr 2) (s.nr 56) (s.nr 44))
    (tail : LedgerNode (s.nr 2) (s.nr 56) (s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0))))
    (next : LedgerNode (s.nr 2) (s.nr 56) (s.nm (s.nr 44+s.nr 41)))
    (prev : LedgerNode (s.nr 2) (s.nr 56) (s.nm (s.nr 44+s.nr 41+s.nr 41)))
    (packed : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) s) :
    let t := (arithmeticStep (eraseLedgerOutputCode 0))^[8*s.nr 2+71] s
    let p := s.nr 44
    let d := s.nr 41
    let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
    let last := s.nm (owner (s.nm 0))
    let nextNode := s.nm (p+d)
    let prevNode := s.nm (p+d+d)
    let positions := Function.update (Function.update (Function.update s.nm (owner (slot+1)) last) last (slot+1)) p 0
    let writes := Function.update (Function.update positions (prevNode+d) nextNode) (nextNode+d+d) prevNode
    t.pc = 77 ∧ t.halted = false ∧ t.nm 0 = s.nm 0-1 ∧
    (∀ i < t.nm 0, (readOutput t)[i]? = (readOutput s)[if i = slot then s.nm 0-1 else i]?) ∧
    (∀ i, 3*s.nm 0 < i → t.nm i = writes i ∧ t.rm i = s.rm i) ∧
    LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) owner t := by
  let node := LedgerNode (s.nr 2) (s.nr 56)
  let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
  let p := s.nr 44
  let d := s.nr 41
  let last := s.nm (owner (s.nm 0))
  let nextNode := s.nm (p+d)
  let prevNode := s.nm (p+d+d)
  have away₁ (i : ℕ) : owner i ≠ p+d := by
    simpa [owner,p,d,stride] using victim.output_owner_ne_link (field := 1) i
  have away₂ (i : ℕ) : owner i ≠ p+d+d := by
    simpa [owner,p,d,stride,Nat.two_mul,Nat.add_assoc] using victim.output_owner_ne_link (field := 2) i
  have notLink₁ (a : ℕ) (ha : node a) : a ≠ p+d := by
    simpa [p,d,stride] using ha.output_ne_link victim (field := 1) (by decide) (by decide)
  have notLink₂ (a : ℕ) (ha : node a) : a ≠ p+d+d := by
    simpa [p,d,stride,Nat.two_mul,Nat.add_assoc] using ha.output_ne_link victim (field := 2) (by decide) (by decide)
  have disjoint : owner (slot+1) ≠ p ∧ p+d ≠ owner (slot+1) ∧ p+d+d ≠ owner (slot+1) ∧
      p+d ≠ p ∧ p+d+d ≠ p ∧ p+d ≠ last ∧ p+d+d ≠ last :=
    ⟨(victim.output_ne_owner (slot+1)).symm,(away₁ _).symm,(away₂ _).symm,
      (notLink₁ p victim).symm,(notLink₂ p victim).symm,(notLink₁ last tail).symm,(notLink₂ last tail).symm⟩
  obtain ⟨alive,height,moved,target,banks⟩ := eraseLedgerOutput_readOutput s hp live slot position inside room
    victim.output_above tail.output_above (room.trans_le next.output_above) (room.trans_le prev.output_above) disjoint
  let t := (arithmeticStep (eraseLedgerOutputCode 0))^[8*s.nr 2+71] s
  have count : t.nm 0 = s.nm 0-1 := by simpa only [readOutput,List.length_map,List.length_range] using height
  have lastIndex : s.nm last = s.nm 0 := by
    have j : s.nm 0-1 < s.nm 0 := by omega
    have endIndex : s.nm 0-1+1 = s.nm 0 := Nat.sub_add_cancel (by omega)
    exact ((packed last (s.nm 0-1) tail).mpr ⟨j,by rw [endIndex]⟩).trans endIndex
  refine ⟨target,alive,count,?_,banks,?_⟩
  · intro i hi
    exact moved i (count ▸ hi)
  apply LedgerPositions.erase packed victim tail inside position lastIndex count
  · intro j _
    change t.nm (owner (j+1)) = _
    have high : s.nr 56 ≤ owner (j+1) := by
      unfold owner ledgerOwnerAddress
      exact output_ledger_address_outside_io (by omega)
    have write := (banks (owner (j+1)) (room.trans_le high)).1
    have noPrev : owner (j+1) ≠ prevNode+d := by
      simpa [owner,prevNode,p,d,stride] using prev.output_owner_ne_link (field := 1) (j+1)
    have noNext : owner (j+1) ≠ nextNode+d+d := by
      simpa [owner,nextNode,p,d,stride,Nat.two_mul,Nat.add_assoc] using next.output_owner_ne_link (field := 2) (j+1)
    change t.nm (owner (j+1)) =
      Function.update (Function.update (Function.update (Function.update (Function.update s.nm (owner (slot+1)) last)
        last (slot+1)) p 0) (prevNode+d) nextNode) (nextNode+d+d) prevNode (owner (j+1)) at write
    rw [write,Function.update_of_ne noNext,Function.update_of_ne noPrev,
      Function.update_of_ne (victim.output_ne_owner (j+1)).symm,Function.update_of_ne (tail.output_ne_owner (j+1)).symm]
    by_cases equal : j = slot
    · subst j
      have own : Function.update s.nm (owner (slot+1)) last
          (ledgerOwnerAddress (s.nr 2) (s.nr 56) (slot+1)) = last :=
        Function.update_self _ _ _
      rw [own]
      simp [last,owner]
    · have diff : owner (j+1) ≠ owner (slot+1) := fun eq =>
        equal (Nat.add_right_cancel (output_ledgerOwnerAddress_injective (s.nr 2) (s.nr 56) eq))
      rw [Function.update_of_ne diff,if_neg equal]
  · intro a aNode
    have write := (banks a (room.trans_le aNode.output_above)).1
    have noPrev : a ≠ prevNode+d := by
      simpa [prevNode,p,d,stride] using aNode.output_ne_link prev (field := 1) (by decide) (by decide)
    have noNext : a ≠ nextNode+d+d := by
      simpa [nextNode,p,d,stride,Nat.two_mul,Nat.add_assoc] using aNode.output_ne_link next (field := 2) (by decide) (by decide)
    change t.nm a = Function.update (Function.update (Function.update (Function.update (Function.update s.nm
      (owner (slot+1)) last) last (slot+1)) p 0) (prevNode+d) nextNode) (nextNode+d+d) prevNode a at write
    rw [write,Function.update_of_ne noNext,Function.update_of_ne noPrev]
    have notOwner : a ≠ owner (slot+1) := aNode.output_ne_owner (slot+1)
    change Function.update (Function.update (Function.update s.nm (owner (slot+1)) last)
      last (slot+1)) p 0 a = if a = p then 0 else if a = last then slot+1 else s.nm a
    by_cases victimEq : a = p
    · simp [Function.update_apply,victimEq]
    · by_cases tailEq : a = last
      · simp [Function.update_apply,victimEq,tailEq]
      · simp [Function.update_apply,victimEq,tailEq,notOwner]

/-- The physical output can contain the same edge ID in two different
pieces during an edit frame. Swap-deletion uses the unique row pointer. -/
theorem swapDelete_perm_filterBy {α : Type*} (key : α → ℕ) (before after : List α) (slot : ℕ)
    (valid : slot < before.length) (unique : (before.map key).Nodup)
    (size : after.length = before.length-1)
    (move : ∀ i < after.length, after[i]? =
      before[if i = slot then before.length-1 else i]?) :
    after.Perm (before.filter fun e => key e ≠ key (before[slot]'valid)) := by
  classical
  have placement (i : ℕ) (hi : i < after.length) :
      after[i]? = before[swapDeleteIndex before.length slot i]? := move i hi
  have noDups := List.Nodup.of_map key unique
  have byIndex (i : ℕ) (ok : i < before.length) :
      key (before[i]'ok) = key (before[slot]'valid) ↔ i = slot := by
    have hi : i < (before.map key).length := by simpa
    have hs : slot < (before.map key).length := by simpa
    simpa only [List.getElem_map] using unique.getElem_inj_iff (i := i) (j := slot) (hi := hi) (hj := hs)
  have postUnique : after.Nodup := by
    apply List.nodup_iff_getElem?_ne_getElem?.mpr
    intro a b hab hb same
    have ha := hab.trans hb
    have kA := swapDeleteIndex_in_range valid (size ▸ ha)
    have kB := swapDeleteIndex_in_range valid (size ▸ hb)
    rw [placement a ha,placement b hb,List.getElem?_eq_getElem kA.1,
      List.getElem?_eq_getElem kB.1,Option.some.injEq] at same
    exact (Nat.ne_of_lt hab) (swapDeleteIndex_injective (size ▸ ha) (size ▸ hb)
      (noDups.getElem_inj_iff.mp same))
  apply (List.perm_ext_iff_of_nodup postUnique (noDups.filter _)).mpr
  intro value
  constructor
  · intro found
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp found
    have hi := (List.getElem?_eq_some_iff.mp hit).1
    have src := swapDeleteIndex_in_range valid (size ▸ hi)
    rw [placement i hi,List.getElem?_eq_getElem src.1,Option.some.injEq] at hit
    refine List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩
    · rw [← hit]
      exact List.getElem_mem src.1
    · intro he
      exact src.2 ((byIndex _ src.1).mp (hit ▸ he))
  · intro found
    obtain ⟨mem,ne⟩ := List.mem_filter.mp found
    obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp hit
    have notSlot : j ≠ slot := fun h => (of_decide_eq_true ne) (eq ▸ (byIndex _ hj).mpr h)
    obtain ⟨i,hi,source⟩ := swapDeleteIndex_surjective valid hj notSlot
    exact List.mem_iff_getElem?.mpr ⟨i,by rw [placement i (size.symm ▸ hi),source,hit]⟩


/-- Projecting the packed rows to edges preserves swap-deletion even
when several pieces temporarily publish edges with the same identity. -/
theorem swapDelete_projectedRows {α β : Type*} (key : α → ℕ) (project : α → β)
    (rows : List α) (after : List β) (slot : ℕ) (inside : slot < rows.length)
    (unique : (rows.map key).Nodup) (size : after.length = rows.length-1)
    (move : ∀ i < after.length, after[i]? = (rows.map project)[if i = slot then rows.length-1 else i]?) :
    after.Perm ((rows.filter fun e => key e ≠ key (rows[slot]'inside)).map project) := by
  let chosen (i : Fin (rows.length-1)) := swapDeleteIndex rows.length slot i.val
  have bounded (i : Fin (rows.length-1)) : chosen i < rows.length :=
    (swapDeleteIndex_in_range inside i.isLt).1
  let packed := List.ofFn fun i : Fin (rows.length-1) => rows[chosen i]'(bounded i)
  have count : packed.length = rows.length-1 := by simp [packed]
  have atRow (i : ℕ) (hi : i < packed.length) : packed[i]? = rows[chosen ⟨i,count ▸ hi⟩]? := by
    have index : i < rows.length-1 := count ▸ hi
    simp [packed,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem (bounded ⟨i,index⟩)]
  have filtered := swapDelete_perm_filterBy key rows packed slot inside unique count atRow
  have output : after = packed.map project := by
    apply List.ext_getElem?
    intro i
    by_cases valid : i < packed.length
    · rw [move i (by omega),List.getElem?_map,List.getElem?_map,atRow i valid]
      rfl
    · have out : after.length ≤ i := by omega
      have no : (packed.map project).length ≤ i := by simpa using Nat.le_of_not_gt valid
      rw [List.getElem?_eq_none out,List.getElem?_eq_none no]
  rw [output]
  exact filtered.map project

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep ledgerOwnerPointerCode)^[4*s.nr 2+13] s
    t.pc = 16 ∧ t.halted = false ∧
      t.nr 4 = ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nr 0) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → t.nr j = s.nr j)) ∧
  (∀ (base : ℕ),
    (appendLedgerOutputCode base).length = 50) ∧
  (∀ (base : ℕ),
    (eraseLedgerOutputCode base).length = 77) ∧
  (∀ (base : ℕ),
    (appendLedgerOutputCode 0).map (relocateBranch base) = appendLedgerOutputCode base) ∧
  (∀ (base : ℕ),
    (eraseLedgerOutputCode 0).map (relocateBranch base) = eraseLedgerOutputCode base) ∧
  (∀ (s : ArithmeticState) (ticks j : ℕ)
    (safe : j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61] : List ℕ)),
    ((arithmeticStep (eraseLedgerOutputCode 0))^[ticks] s).nr j = s.nr j) ∧
  (∀ (s : ArithmeticState) (ticks j : ℕ)
    (safe : j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61] : List ℕ)),
    ((arithmeticStep (appendLedgerOutputCode 0))^[ticks] s).nr j = s.nr j) ∧
  (∀ {s t : ArithmeticState} (nat : ∀ i ≤ 3*s.nm 0, t.nm i = s.nm i)
    (real : t.rm = s.rm),
    readOutput t = readOutput s) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false)
    (node : 3*s.nm 0 < s.nr 44) (head : 3*s.nm 0 < s.nr 45)
    (next : 3*s.nm 0 < s.nm (s.nr 45+s.nr 41)),
    readOutput ((arithmeticStep linkLedgerRowCode)^[10] s) = readOutput s) ∧
  (∀ (s : ArithmeticState) (pc : s.pc = 0) (live : s.halted = false)
    (prev : 3*s.nm 0 < s.nm (s.nr 44+s.nr 41+s.nr 41))
    (next : 3*s.nm 0 < s.nm (s.nr 44+s.nr 41)),
    readOutput ((arithmeticStep unlinkLedgerRowCode)^[9] s) = readOutput s) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    (room : 3*(s.nm 0+1) < s.nr 56)
    (head : s.nr 56 ≤ s.nr 45) (node : s.nr 56 ≤ s.nr 44)
    (next : s.nr 56 ≤ s.nm (s.nr 45+s.nr 41))
    (headDistinct : s.nr 45+s.nr 41 ≠ s.nr 44)
    (headOwner : s.nr 45+s.nr 41 ≠ ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0+1)),
    let t := (arithmeticStep (appendLedgerOutputCode 0))^[4*s.nr 2+47] s
    let p := s.nr 44
    let h := s.nr 45
    let d := s.nr 41
    let neighbor := s.nm (h+d)
    let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0+1)
    let positions := Function.update (Function.update s.nm p (s.nm 0+1)) owner p
    let links := Function.update (Function.update (Function.update (Function.update
      positions (p+d) neighbor) (p+d+d) h) (h+d) p) (neighbor+d+d) p
    readOutput t = readOutput s ++ [cachedRow s] ∧ t.pc = 50 ∧ t.halted = false ∧
    (∀ a, 3*(s.nm 0+1) < a → t.nm a = links a ∧ t.rm a = s.rm a)) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (live : s.halted = false)
    (slot : ℕ) (position : s.nm (s.nr 44) = slot+1) (inside : slot < s.nm 0)
    (room : 3*s.nm 0 < s.nr 56) (victimHigh : s.nr 56 ≤ s.nr 44)
    (tailHigh : s.nr 56 ≤ s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0)))
    (nextHigh : 3*s.nm 0 < s.nm (s.nr 44+s.nr 41))
    (prevHigh : 3*s.nm 0 < s.nm (s.nr 44+s.nr 41+s.nr 41))
    (disjoint : let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56) (slot+1)
      let tailNode := s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0))
      owner ≠ s.nr 44 ∧ s.nr 44+s.nr 41 ≠ owner ∧ s.nr 44+s.nr 41+s.nr 41 ≠ owner ∧
      s.nr 44+s.nr 41 ≠ s.nr 44 ∧ s.nr 44+s.nr 41+s.nr 41 ≠ s.nr 44 ∧
      s.nr 44+s.nr 41 ≠ tailNode ∧ s.nr 44+s.nr 41+s.nr 41 ≠ tailNode),
    let t := (arithmeticStep (eraseLedgerOutputCode 0))^[8*s.nr 2+71] s
    let d := s.nr 41
    let next := s.nm (s.nr 44+d)
    let prev := s.nm (s.nr 44+d+d)
    let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56) (slot+1)
    let tailNode := s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0))
    let positions := Function.update (Function.update (Function.update s.nm owner tailNode) tailNode (slot+1)) (s.nr 44) 0
    let links := Function.update (Function.update positions (prev+d) next) (next+d+d) prev
    t.halted = false ∧ (readOutput t).length = s.nm 0-1 ∧
    (∀ i < s.nm 0-1, (readOutput t)[i]? = (readOutput s)[if i = slot then s.nm 0-1 else i]?) ∧
    t.pc = 77 ∧ (∀ a, 3*s.nm 0 < a → t.nm a = links a ∧ t.rm a = s.rm a)) ∧
  (∀ (node : ℕ → Prop) (owner : ℕ → ℕ) (s : ArithmeticState)
    (count : s.nm 0 = 0) (zero : ∀ a, node a → s.nm a = 0),
    LedgerPositions node owner s) ∧
  (∀ {node : ℕ → Prop} {owner : ℕ → ℕ} {s t : ArithmeticState}
    {p : ℕ} (index : LedgerPositions node owner s) (fresh : s.nm p = 0)
    (count : t.nm 0 = s.nm 0+1)
    (existing : ∀ i < s.nm 0, t.nm (owner (i+1)) = s.nm (owner (i+1)))
    (new : t.nm (owner (s.nm 0+1)) = p)
    (position : ∀ a, node a → t.nm a = if a = p then s.nm 0+1 else s.nm a),
    LedgerPositions node owner t) ∧
  (∀ {node : ℕ → Prop} {owner : ℕ → ℕ} {s t : ArithmeticState}
    {p tail i : ℕ} (index : LedgerPositions node owner s) (victim : node p) (last : node tail)
    (inside : i < s.nm 0) (pIndex : s.nm p = i+1) (tailIndex : s.nm tail = s.nm 0)
    (count : t.nm 0 = s.nm 0-1)
    (owners : ∀ j < s.nm 0-1,
      t.nm (owner (j+1)) = if j = i then tail else s.nm (owner (j+1)))
    (positions : ∀ a, node a → t.nm a = if a = p then 0 else if a = tail then i+1 else s.nm a),
    LedgerPositions node owner t) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (live : s.halted = false)
    (room : 3*(s.nm 0+1) < s.nr 56) (stride : s.nr 41 = 8*2^s.nr 2)
    (node : LedgerNode (s.nr 2) (s.nr 56) (s.nr 44))
    (head : LedgerNode (s.nr 2) (s.nr 56) (s.nr 45))
    (next : LedgerNode (s.nr 2) (s.nr 56) (s.nm (s.nr 45+s.nr 41)))
    (fresh : s.nm (s.nr 44) = 0)
    (packed : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) s),
    let t := (arithmeticStep (appendLedgerOutputCode 0))^[4*s.nr 2+47] s
    LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (live : s.halted = false)
    (slot : ℕ) (position : s.nm (s.nr 44) = slot+1) (inside : slot < s.nm 0)
    (room : 3*s.nm 0 < s.nr 56) (stride : s.nr 41 = 8*2^s.nr 2)
    (victim : LedgerNode (s.nr 2) (s.nr 56) (s.nr 44))
    (tail : LedgerNode (s.nr 2) (s.nr 56) (s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0))))
    (next : LedgerNode (s.nr 2) (s.nr 56) (s.nm (s.nr 44+s.nr 41)))
    (prev : LedgerNode (s.nr 2) (s.nr 56) (s.nm (s.nr 44+s.nr 41+s.nr 41)))
    (packed : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) s),
    let t := (arithmeticStep (eraseLedgerOutputCode 0))^[8*s.nr 2+71] s
    let p := s.nr 44
    let d := s.nr 41
    let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
    let last := s.nm (owner (s.nm 0))
    let nextNode := s.nm (p+d)
    let prevNode := s.nm (p+d+d)
    let positions := Function.update (Function.update (Function.update s.nm (owner (slot+1)) last) last (slot+1)) p 0
    let writes := Function.update (Function.update positions (prevNode+d) nextNode) (nextNode+d+d) prevNode
    t.pc = 77 ∧ t.halted = false ∧ t.nm 0 = s.nm 0-1 ∧
    (∀ i < t.nm 0, (readOutput t)[i]? = (readOutput s)[if i = slot then s.nm 0-1 else i]?) ∧
    (∀ i, 3*s.nm 0 < i → t.nm i = writes i ∧ t.rm i = s.rm i) ∧
    LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) owner t) ∧
  (∀ {α : Type*} (key : α → ℕ) (before after : List α) (slot : ℕ)
    (valid : slot < before.length) (unique : (before.map key).Nodup)
    (size : after.length = before.length-1)
    (move : ∀ i < after.length, after[i]? =
      before[if i = slot then before.length-1 else i]?),
    after.Perm (before.filter fun e => key e ≠ key (before[slot]'valid))) ∧
  (∀ {α β : Type*} (key : α → ℕ) (project : α → β)
    (rows : List α) (after : List β) (slot : ℕ) (inside : slot < rows.length)
    (unique : (rows.map key).Nodup) (size : after.length = rows.length-1)
    (move : ∀ i < after.length, after[i]? = (rows.map project)[if i = slot then rows.length-1 else i]?),
    after.Perm ((rows.filter fun e => key e ≠ key (rows[slot]'inside)).map project)) :=
  ⟨@ledgerOwnerPointer_correct,
    @appendLedgerOutputCode_length,
    @eraseLedgerOutputCode_length,
    @appendLedgerOutput_relocate,
    @eraseLedgerOutput_relocate,
    @eraseLedgerOutput_controls,
    @appendLedgerOutput_controls,
    @readOutput_of_natural_prefix,
    @linkLedgerRow_readOutput,
    @unlinkLedgerRow_readOutput,
    @appendLedgerOutput_readOutput,
    @eraseLedgerOutput_readOutput,
    @LedgerPositions.empty,
    @LedgerPositions.insert,
    @LedgerPositions.erase,
    @appendLedgerOutput_positions,
    @eraseLedgerOutput_positions,
    @swapDelete_perm_filterBy,
    @swapDelete_projectedRows⟩

#print axioms solution
