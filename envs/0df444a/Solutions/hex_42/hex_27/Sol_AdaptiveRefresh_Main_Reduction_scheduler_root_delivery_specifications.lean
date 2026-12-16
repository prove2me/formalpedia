-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_root_delivery_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T17:50:09.820231+00:00
-- url     : https://prove2.me/submissions/2edfde94-0b25-40f1-80d6-30e81b33464e

import Definitions.hex_4c.hex_50.Def_AdaptiveRefresh_Main_Reduction_SchedulerRootDelivery
import Theorems.hex_f3.hex_31.Thm_AdaptiveRefresh_Main_Reduction_scheduler_public_update_specifications
import Theorems.hex_f5.hex_59.Thm_AdaptiveRefresh_Main_Reduction_scheduler_replay_frame_batch_specifications
import Theorems.hex_ae.hex_65.Thm_AdaptiveRefresh_Main_Reduction_scheduler_online_block_specifications
import Theorems.hex_ac.hex_07.Thm_AdaptiveRefresh_Main_Reduction_child_register_specifications
import Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
import Theorems.hex_f2.hex_bf.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_input_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction



set_option linter.defProp false in
private abbrev schedulerPublish_selectRoot := @scheduler_public_update_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev decomposerUpdateSetup_correct := @scheduler_public_update_specifications.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerResetJump_online := @scheduler_online_block_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev scheduler_frame_handler_specifications := @scheduler_replay_frame_batch_specifications.2.1

set_option linter.defProp false in
private abbrev restoreChildRegistersCode_length := @child_register_specifications.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev StoredChild.same_banks := @scheduler_child_context_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev ChildInputArrays.preserve_input := @scheduler_child_input_specifications.{0, 0}.2.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerResume_online := @scheduler_frame_handler_specifications.2.2.2.2.1

set_option linter.defProp false in
private abbrev schedulerMount_online := @scheduler_frame_handler_specifications.2.2.2.2.2.1

private theorem administrative_work {s u t : InteractionState} {a b : ℕ}
    (first : u = {s with machine := u.machine,work := s.work+a})
    (second : t = {u with machine := t.machine,work := u.work+b}) :
    t = {s with machine := t.machine,work := s.work+(b+a)} := by
  calc
    t = {u with machine := t.machine,work := u.work+b} := second
    _ = _ := by rw [first]; simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem schedulerPublish_deliverRoot (P pre post : OnlineProgram)
    (resume target n m T : ℕ) (regs : List (Bool × ℕ)) (ε φ : ℝ)
    (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (child : ArithmeticState)
    (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false) (running : s.done = false)
    (add : Bool) (id u v : ℕ) (message : s.message = forwardedMessage add id u v 1)
    (stored : StoredChild regs (atContext s.machine 1) child)
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (buffers : ArithmeticState)
    {old : EncodedUpdate} (input : ChildInputArrays buffers n m φ G old)
    (metadata : ∀ j : Fin 9, s.machine.nm (metadataHead (atContext s.machine 1)+j.val) =
      buffers.nr (childMetadataRegisters[j.val]'j.isLt))
    (saved : buffers.nr 54 = target) (floor : buffers.nr 56 = s.machine.nr 56)
    (nat : buffers.nm = s.machine.nm) (real : buffers.rm = s.machine.rm)
    (separateN : buffers.nr 17+buffers.nr 21 ≤ buffers.nr 19)
    (separateR : buffers.nr 18+buffers.nr 22 ≤ buffers.nr 20)
    (roomN : buffers.nr 19+4 ≤ buffers.nr 56) (roomR : buffers.nr 20+1 ≤ buffers.nr 56)
    (fits : 1 < 2^s.machine.nr 2)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2) :
    let ticks := 3+((if add then 41 else 24)+
      (24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1)))
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
    t.machine.pc = resume ∧ activeChildState t.machine child.pc = child ∧
    ChildInputArrays t.machine n m φ G t.message ∧ ChildLogConfigured t.machine ∧
    t.machine.nr 1 = 1 ∧ t.machine.nr 1 < 2^t.machine.nr 2 ∧
    (∀ j, j ∈ ([2,38,41,56,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ i, i < buffers.nr 19 ∨ buffers.nr 19+4 ≤ i → t.machine.nm i = s.machine.nm i) ∧
    (∀ i ≠ buffers.nr 20, t.machine.rm i = s.machine.rm i) ∧
    (∀ j, 17 ≤ j → j ≤ 22 → t.machine.nr j = buffers.nr j) ∧
    t.machine.nr 54 = target ∧ t.machine.rr 62 = s.machine.rr 62 := by
  let run := onlineStep P n m 0 T ε G false S ω
  let a := (if add then 7 else 3)+1
  let b := 24+regs.length*(4*s.machine.nr 2+11)
  let c := if add then 41 else 24
  let x := run^[a] s
  let y := run^[b] x
  let z := run^[c] y
  let w := run^[3] z
  let t := w
  let mountPre := pre ++ [.yield] ++ unweightedUpdateGuard (pre.length+1) (pre.length+9) ++ [.core (.natConst 1 1)]
  let mount := (schedulerMountCode mountPre.length regs).map OnlineInstruction.core
  let updatePre := mountPre ++ mount
  let update := decomposerUpdateSetup updatePre.length
  let resetPre := updatePre ++ update
  let tail : OnlineProgram := resetStoreLogCode.map .core ++ [.core (.jump resume)] ++ post
  have mountLength : mountPre.length = pre.length+10 := by simp [mountPre,unweightedUpdateGuard]
  have updateLength : updatePre.length = mountPre.length+24+14*regs.length := by
    have metadataLength : (metadataCode false).length = 24 := rfl
    simp [updatePre,mount,schedulerMountCode,metadataLength,restoreChildRegistersCode_length,Nat.add_assoc]
  have resetLength : resetPre.length = updatePre.length+21 := by
    simp [resetPre,update,decomposerUpdateSetup,copyDecomposerNatCode]
  have shape : P = mountPre ++ mount ++ update ++ tail := by
    rw [layout]
    simp [schedulerPublishCode,mountPre,mount,update,updatePre,tail,unweightedUpdateGuard,
      List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    congr 1
    omega
  obtain ⟨xStatus,xPC,xLive,xSlot,xBits,xFloor,xMeta,xNat,xReal,xRegs,xReals⟩ :=
    schedulerPublish_selectRoot P pre post resume n m T regs ε G S ω s layout pc live running add id u v message
  have xRunning : x.done = false := (congrArg InteractionState.done xStatus).trans running
  have xMsg : x.message = forwardedMessage add id u v 1 :=
    (congrArg InteractionState.message xStatus).trans message
  have storedX : StoredChild regs x.machine child :=
    stored.same_banks xSlot xBits xFloor xNat xReal
  have supportedX : RegistersSupported regs (activeChildState x.machine 0) := by
    refine ⟨?_,?_⟩
    · intro r missing
      change x.machine.nr (childReg r) = 0
      rw [xRegs _ (by unfold childReg; omega) (by unfold childReg; omega) (by unfold childReg; omega)]
      exact supported.natural r missing
    · intro r missing
      change x.machine.rr (childReg r) = 0
      rw [xReals _ (by unfold childReg; omega) (by unfold childReg; omega)]
      exact supported.real r missing
  have mountLayout : P = mountPre ++ mount ++ (update++tail) := by simpa only [List.append_assoc] using shape
  have mounted := schedulerMount_online P mountPre (update++tail) regs n m T ε G S ω x child mountLayout
    (xPC.trans mountLength.symm) xLive xRunning storedX supportedX
  dsimp only at mounted
  rw [xBits] at mounted
  obtain ⟨yStatus,yPC,yLive,yChild,yMeta,yNat,yReal,yKeep,yStrength⟩ := mounted
  have yBuffers (j : ℕ) (range : 17 ≤ j ∧ j ≤ 24 ∨ j = 54) : y.machine.nr j = buffers.nr j := by
    have xMetaAt : x.machine.nr 57 = s.machine.nr 57 := xMeta
    have xSlotAt : x.machine.nr 1 = 1 := xSlot
    have h (k : Fin 9) : y.machine.nr (childMetadataRegisters[k.val]'k.isLt) =
        buffers.nr (childMetadataRegisters[k.val]'k.isLt) := by
      rw [yMeta,show metadataHead x.machine = metadataHead (atContext s.machine 1) by
        simp only [metadataHead,atContext,xMetaAt,xSlotAt,Function.update_self,
          Function.update_of_ne (by decide : (57 : ℕ) ≠ 1)],xNat,metadata]
    rcases range with range | rfl
    · obtain ⟨lo,hi⟩ := range
      interval_cases j
      all_goals first | exact h 0 | exact h 1 | exact h 2 | exact h 3 | exact h 4 | exact h 5 | exact h 6 | exact h 7
    · exact h 8
  have yControl (j : ℕ) (allowed : j = 1 ∨ j = 2 ∨ 10 ≤ j ∧ j < 64)
      (outside : j ∉ childMetadataRegisters) (one : j ≠ 1) (zero : j ≠ 8) (tag : j ≠ 13) :
      y.machine.nr j = s.machine.nr j := (yKeep j allowed outside).trans (xRegs j one zero tag)
  have yFloor : y.machine.nr 56 = buffers.nr 56 := (yControl 56 (by decide) (by decide) (by decide) (by decide) (by decide)).trans floor.symm
  have ySlot : y.machine.nr 1 = 1 := (yKeep 1 (by decide) (by decide)).trans xSlot
  have yInput : ChildInputArrays y.machine n m φ G old :=
    input.preserve_input (fun j h => yBuffers j (Or.inl h)) yFloor
      (fun i _ => congrFun (yNat.trans (xNat.trans nat.symm)) i)
      (fun i _ => congrFun (yReal.trans (xReal.trans real.symm)) i)
  have yRunning : y.done = false := (congrArg InteractionState.done yStatus).trans xRunning
  have yMessage : y.message = forwardedMessage add id u v 1 :=
    (congrArg InteractionState.message yStatus).trans xMsg
  have assembled : P = updatePre ++ decomposerUpdateSetup updatePre.length ++ tail := by
    simpa only [updatePre,update] using shape
  have loaded := decomposerUpdateSetup_correct updatePre tail n m T ε φ G S ω y (yPC.trans updateLength.symm)
    yLive yRunning yInput
    (by rw [yBuffers 17 (by decide),yBuffers 21 (by decide),yBuffers 19 (by decide)]; exact separateN)
    (by rw [yBuffers 18 (by decide),yBuffers 22 (by decide),yBuffers 20 (by decide)]; exact separateR)
    (by rw [yBuffers 19 (by decide),yFloor]; exact roomN) (by rw [yBuffers 20 (by decide),yFloor]; exact roomR)
    add id u v 1 yMessage
  dsimp only at loaded
  rw [← assembled] at loaded
  obtain ⟨zStatus,zPC,zLive,zInput,zRegs,zNat,zReal,zReals⟩ := loaded
  have zRunning : z.done = false := (congrArg InteractionState.done zStatus).trans yRunning
  have resetLayout : P = resetPre ++ resetStoreLogCode.map .core ++ [.core (.jump resume)] ++ post := by
    simpa only [resetPre,updatePre,tail,List.append_assoc] using shape
  have reset := schedulerResetJump_online P resetPre post resume n m T ε G S ω z resetLayout
    (zPC.trans resetLength.symm) zLive zRunning
  change w = _ at reset
  have parkedPC : w.machine.nr 54 = target := by
    rw [reset]
    simpa using (zRegs 54 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((yBuffers 54 (by decide)).trans saved)
  have tLive : t.machine.halted = false := by change w.machine.halted = false; rw [reset]; exact zLive
  have tPC : t.machine.pc = resume := by change w.machine.pc = resume; rw [reset]
  have tReals : t.machine.rr = z.machine.rr := by change w.machine.rr = z.machine.rr; rw [reset]
  have keepZ (j : ℕ) (ok : j = 1 ∨ j = 2 ∨ 38 ≤ j ∧ j ≤ 41 ∨ 56 ≤ j) :
      z.machine.nr j = y.machine.nr j :=
    zRegs j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have keepT (j : ℕ) (ok : j ≠ 8 ∧ j ≠ 40 ∧ j ≠ 55) : t.machine.nr j = z.machine.nr j := by
    change w.machine.nr j = z.machine.nr j
    rw [reset]
    simp [ok.1,ok.2.1]
  have tSlot : t.machine.nr 1 = 1 := (keepT 1 (by decide)).trans ((keepZ 1 (by omega)).trans ySlot)
  have tBits : t.machine.nr 2 = s.machine.nr 2 := (keepT 2 (by decide)).trans
    ((keepZ 2 (by omega)).trans (yControl 2 (by decide) (by decide) (by decide) (by decide) (by decide)))
  have tFloor : t.machine.nr 56 = s.machine.nr 56 :=
    (keepT 56 (by decide)).trans ((keepZ 56 (by omega)).trans (yFloor.trans floor))
  have bankN : t.machine.nm = z.machine.nm := by change w.machine.nm = z.machine.nm; rw [reset]
  have bankR : t.machine.rm = z.machine.rm := by change w.machine.rm = z.machine.rm; rw [reset]
  have high (i : ℕ) : y.machine.nr 56 ≤ contextAddress (s.machine.nr 2) 1 (s.machine.nr 56+childDataCell i) := by
    rw [yFloor,floor]
    unfold contextAddress
    have positive : 0 < 2^s.machine.nr 2 := by positivity
    have := Nat.le_mul_of_pos_right (s.machine.nr 56+childDataCell i) positive
    omega
  have childView : activeChildState t.machine child.pc = child := by
    have yView : activeChildState y.machine child.pc = child := yChild
    rw [← yView]
    have yBits : y.machine.nr 2 = s.machine.nr 2 := yControl 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have highNat (i : ℕ) : t.machine.nm (contextAddress (s.machine.nr 2) 1 (s.machine.nr 56+childDataCell i)) =
        y.machine.nm (contextAddress (s.machine.nr 2) 1 (s.machine.nr 56+childDataCell i)) := by
      rw [bankN,zNat]
      exact Or.inr ((by rw [yBuffers 19 (by decide),yFloor]; exact roomN : y.machine.nr 19+4 ≤ y.machine.nr 56).trans (high i))
    have highReal (i : ℕ) : t.machine.rm (contextAddress (s.machine.nr 2) 1 (s.machine.nr 56+childDataCell i)) =
        y.machine.rm (contextAddress (s.machine.nr 2) 1 (s.machine.nr 56+childDataCell i)) := by
      rw [bankR,zReal]
      have room : y.machine.nr 20+1 ≤ y.machine.nr 56 := by rw [yBuffers 20 (by decide),yFloor]; exact roomR
      have := high i
      omega
    have highRegs (i : ℕ) : t.machine.nr (childReg i) = y.machine.nr (childReg i) :=
      (keepT _ (by unfold childReg; omega)).trans (keepZ _ (by unfold childReg; omega))
    have highReals (i : ℕ) : t.machine.rr (childReg i) = y.machine.rr (childReg i) := by
      rw [tReals]
      exact zReals _ (by unfold childReg; omega)
    simp only [activeChildState,virtualState,contextBankView,tSlot,tBits,tFloor,ySlot,yBits,yFloor,floor,
      tLive,yLive,highNat,highReal,highRegs,highReals]
    have liveAt : y.machine.halted = false := yLive
    rw [liveAt]
  have resetLog : ChildLogConfigured t.machine := by
    refine ⟨by rw [tSlot]; decide,?_,⟨0,?_⟩⟩
    · rw [keepT 41 (by decide),keepZ 41 (by omega),yControl 41 (by decide) (by decide) (by decide) (by decide) (by decide),tBits]
      exact logStride
    · rw [tBits,tFloor]
      change w.machine.nr 40 = _
      rw [reset]
      change z.machine.nr 38 = _
      rw [keepZ 38 (by omega),yControl 38 (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact logBase
  dsimp only
  rw [Function.iterate_add_apply run 3,Function.iterate_add_apply run c,Function.iterate_add_apply run b]
  refine ⟨?_,tLive,tPC,childView,?_,resetLog,tSlot,by rw [tSlot,tBits]; exact fits,
    ?_,?_,?_,?_,parkedPC,?_⟩
  · have resetState : w = {z with machine := w.machine,work := z.work+3} := by rw [reset]
    exact administrative_work (administrative_work (administrative_work xStatus yStatus) zStatus) resetState
  · have resetMessage := congrArg InteractionState.message reset
    have loadedMessage := congrArg InteractionState.message zStatus
    rw [show t.message = y.message from resetMessage.trans loadedMessage]
    exact zInput.preserve_input (fun j h => keepT j (by omega)) (keepT 56 (by decide))
      (fun i _ => congrFun bankN i) (fun i _ => congrFun bankR i)
  · intro j safe
    have known : (j = 2 ∨ 10 ≤ j ∧ j < 64) ∧ j ≠ 1 ∧ j ≠ 8 ∧ j ≠ 13 ∧ j ≠ 40 ∧ j ≠ 55 ∧
        j ∉ childMetadataRegisters := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at safe
      rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have setup : j = 1 ∨ j = 2 ∨ 38 ≤ j ∧ j ≤ 41 ∨ 56 ≤ j := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at safe
      omega
    exact (keepT j (by omega)).trans ((keepZ j setup).trans
      (yControl j (by omega) (by tauto) (by omega) (by omega) (by omega)))
  · intro i safe
    rw [bankN,zNat i (by rwa [yBuffers 19 (by decide)]),yNat,xNat]
  · intro i safe
    rw [bankR,zReal i (by rwa [yBuffers 20 (by decide)]),yReal,xReal]
  · intro j lower upper
    exact (keepT j (by omega)).trans ((zRegs j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)).trans (yBuffers j (Or.inl ⟨lower,by omega⟩)))
  · exact (congrFun tReals 62).trans ((zReals 62 (by decide)).trans
      (yStrength.trans (xReals 62 (by decide) (by decide))))

private theorem schedulerPublish_resumeRoot (P pre post resumePre resumePost : OnlineProgram)
    (before after : List ℕ) (target n m T : ℕ) (regs : List (Bool × ℕ)) (ε φ : ℝ)
    (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (child : ArithmeticState)
    (layout : P = pre ++ schedulerPublishCode pre.length resumePre.length regs ++ post)
    (resumeLayout : P = resumePre ++ (resumeDispatchCode resumePre.length (before++target::after)).map .core ++ resumePost)
    (smaller : ∀ address ∈ before, address < target)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false) (running : s.done = false)
    (add : Bool) (id u v : ℕ) (message : s.message = forwardedMessage add id u v 1)
    (stored : StoredChild regs (atContext s.machine 1) child)
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (buffers : ArithmeticState)
    {old : EncodedUpdate} (input : ChildInputArrays buffers n m φ G old)
    (metadata : ∀ j : Fin 9, s.machine.nm (metadataHead (atContext s.machine 1)+j.val) =
      buffers.nr (childMetadataRegisters[j.val]'j.isLt))
    (saved : buffers.nr 54 = target) (floor : buffers.nr 56 = s.machine.nr 56)
    (nat : buffers.nm = s.machine.nm) (real : buffers.rm = s.machine.rm)
    (separateN : buffers.nr 17+buffers.nr 21 ≤ buffers.nr 19)
    (separateR : buffers.nr 18+buffers.nr 22 ≤ buffers.nr 20)
    (roomN : buffers.nr 19+4 ≤ buffers.nr 56) (roomR : buffers.nr 20+1 ≤ buffers.nr 56)
    (fits : 1 < 2^s.machine.nr 2)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2) :
    let ticks := (2*before.length+3)+(3+((if add then 41 else 24)+
      (24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1))))
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
    t.machine.pc = target ∧ activeChildState t.machine child.pc = child ∧
    ChildInputArrays t.machine n m φ G t.message ∧ ChildLogConfigured t.machine ∧
    t.machine.nr 1 = 1 ∧ t.machine.nr 1 < 2^t.machine.nr 2 ∧
    (∀ j, j ∈ ([2,38,41,56,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ i, i < buffers.nr 19 ∨ buffers.nr 19+4 ≤ i → t.machine.nm i = s.machine.nm i) ∧
    (∀ i ≠ buffers.nr 20, t.machine.rm i = s.machine.rm i) ∧
    (∀ j, 17 ≤ j → j ≤ 22 → t.machine.nr j = buffers.nr j) ∧
    let deliverTicks := 3+((if add then 41 else 24)+
      (24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1)))
    let delivery := (onlineStep P n m 0 T ε G false S ω)^[deliverTicks] s
    delivery.machine.pc = resumePre.length ∧ delivery.done = false ∧ delivery.machine.halted = false ∧
      delivery.machine.nr 1 = 1 ∧ delivery.history.2.2 = s.history.2.2 ∧
      ChildInputArrays delivery.machine n m φ G s.message ∧ delivery.machine.nr 54 = target ∧
      t.machine.rr 62 = s.machine.rr 62 := by
  let run := onlineStep P n m 0 T ε G false S ω
  let deliverTicks := 3+((if add then 41 else 24)+
    (24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1)))
  let dispatchTicks := 2*before.length+3
  let delivery := run^[deliverTicks] s
  let t := run^[dispatchTicks] delivery
  obtain ⟨deliveryStatus,deliveryLive,deliveryPC,deliveryChild,deliveryInput,deliveryLog,
    deliverySlot,deliveryFits,deliveryControl,deliveryNat,deliveryReal,deliveryBuffers,parkedPC,deliveryStrength⟩ :=
    schedulerPublish_deliverRoot P pre post resumePre.length target n m T regs ε φ G S ω
      s child layout pc live running add id u v message stored supported buffers input metadata
      saved floor nat real separateN separateR roomN roomR fits logBase logStride
  have deliveryRunning : delivery.done = false := (congrArg InteractionState.done deliveryStatus).trans running
  obtain ⟨status,finalPC,finalLive,finalNat,finalReal,finalReals,keep⟩ :=
    schedulerResume_online P resumePre resumePost before after target n m T ε G S ω delivery
      resumeLayout deliveryPC deliveryLive deliveryRunning parkedPC smaller
  have finalChild : activeChildState t.machine child.pc = child := by
    have deliveredView : activeChildState delivery.machine child.pc = child := deliveryChild
    rw [← deliveredView]
    have registers (i : ℕ) : t.machine.nr (childReg i) = delivery.machine.nr (childReg i) :=
      keep _ (by unfold childReg; omega)
    have natAt : t.machine.nm = delivery.machine.nm := finalNat
    have realAt : t.machine.rm = delivery.machine.rm := finalReal
    have realsAt : t.machine.rr = delivery.machine.rr := finalReals
    have slotAt : t.machine.nr 1 = delivery.machine.nr 1 := keep 1 (by decide)
    have bitsAt : t.machine.nr 2 = delivery.machine.nr 2 := keep 2 (by decide)
    have floorAt : t.machine.nr 56 = delivery.machine.nr 56 := keep 56 (by decide)
    have haltedAt : t.machine.halted = delivery.machine.halted := finalLive.trans deliveryLive.symm
    simp only [activeChildState,virtualState,natAt,realAt,realsAt,haltedAt,slotAt,bitsAt,floorAt,registers]
  have finalMessage := congrArg InteractionState.message status
  have deliveredMessage := congrArg InteractionState.message deliveryStatus
  have deliveredHistory := congrArg (fun q : InteractionState => q.history.2.2) deliveryStatus
  have finalInput : ChildInputArrays t.machine n m φ G t.message := by
    rw [finalMessage]
    exact deliveryInput.preserve_input (fun j h => keep j (by omega)) (keep 56 (by decide))
      (fun i _ => congrFun finalNat i) (fun i _ => congrFun finalReal i)
  have finalLog : ChildLogConfigured t.machine := by
    obtain ⟨i,point⟩ := deliveryLog.cursor
    refine ⟨by rw [keep 1 (by decide)]; exact deliveryLog.active,?_,⟨i,?_⟩⟩
    · rw [keep 41 (by decide),keep 2 (by decide)]; exact deliveryLog.stride
    · rw [keep 40 (by decide),keep 2 (by decide),keep 56 (by decide)]; exact point
  have finalStatus : t = {s with machine := t.machine,work := s.work+(dispatchTicks+deliverTicks)} :=
    administrative_work deliveryStatus status
  dsimp only
  rw [Function.iterate_add_apply run dispatchTicks deliverTicks]
  refine ⟨finalStatus,finalLive,finalPC,finalChild,finalInput,finalLog,
    (keep 1 (by decide)).trans deliverySlot,?_,?_,?_,?_,?_,?_⟩
  · rw [keep 1 (by decide),keep 2 (by decide)]; exact deliveryFits
  · intro j allowed
    exact (keep j (by simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed; omega)).trans
      (deliveryControl j allowed)
  · intro i range
    exact (congrFun finalNat i).trans (deliveryNat i range)
  · intro i range
    exact (congrFun finalReal i).trans (deliveryReal i range)
  · intro j lower upper
    exact (keep j (by omega)).trans (deliveryBuffers j lower upper)
  · refine ⟨deliveryPC,deliveryRunning,deliveryLive,deliverySlot,deliveredHistory,?_,parkedPC,(congrFun finalReals 62).trans deliveryStrength⟩
    rw [← deliveredMessage]
    exact deliveryInput

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction



theorem solution :
  (∀ (P pre post : OnlineProgram)
    (resume target n m T : ℕ) (regs : List (Bool × ℕ)) (ε φ : ℝ)
    (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (child : ArithmeticState)
    (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false) (running : s.done = false)
    (add : Bool) (id u v : ℕ) (message : s.message = forwardedMessage add id u v 1)
    (stored : StoredChild regs (atContext s.machine 1) child)
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (buffers : ArithmeticState)
    {old : EncodedUpdate} (input : ChildInputArrays buffers n m φ G old)
    (metadata : ∀ j : Fin 9, s.machine.nm (metadataHead (atContext s.machine 1)+j.val) =
      buffers.nr (childMetadataRegisters[j.val]'j.isLt))
    (saved : buffers.nr 54 = target) (floor : buffers.nr 56 = s.machine.nr 56)
    (nat : buffers.nm = s.machine.nm) (real : buffers.rm = s.machine.rm)
    (separateN : buffers.nr 17+buffers.nr 21 ≤ buffers.nr 19)
    (separateR : buffers.nr 18+buffers.nr 22 ≤ buffers.nr 20)
    (roomN : buffers.nr 19+4 ≤ buffers.nr 56) (roomR : buffers.nr 20+1 ≤ buffers.nr 56)
    (fits : 1 < 2^s.machine.nr 2)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2),
    let ticks := 3+((if add then 41 else 24)+
      (24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1)))
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
    t.machine.pc = resume ∧ activeChildState t.machine child.pc = child ∧
    ChildInputArrays t.machine n m φ G t.message ∧ ChildLogConfigured t.machine ∧
    t.machine.nr 1 = 1 ∧ t.machine.nr 1 < 2^t.machine.nr 2 ∧
    (∀ j, j ∈ ([2,38,41,56,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ i, i < buffers.nr 19 ∨ buffers.nr 19+4 ≤ i → t.machine.nm i = s.machine.nm i) ∧
    (∀ i ≠ buffers.nr 20, t.machine.rm i = s.machine.rm i) ∧
    (∀ j, 17 ≤ j → j ≤ 22 → t.machine.nr j = buffers.nr j) ∧
    t.machine.nr 54 = target ∧ t.machine.rr 62 = s.machine.rr 62) ∧
  (∀ (P pre post resumePre resumePost : OnlineProgram)
    (before after : List ℕ) (target n m T : ℕ) (regs : List (Bool × ℕ)) (ε φ : ℝ)
    (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (child : ArithmeticState)
    (layout : P = pre ++ schedulerPublishCode pre.length resumePre.length regs ++ post)
    (resumeLayout : P = resumePre ++ (resumeDispatchCode resumePre.length (before++target::after)).map .core ++ resumePost)
    (smaller : ∀ address ∈ before, address < target)
    (pc : s.machine.pc = pre.length+1) (live : s.machine.halted = false) (running : s.done = false)
    (add : Bool) (id u v : ℕ) (message : s.message = forwardedMessage add id u v 1)
    (stored : StoredChild regs (atContext s.machine 1) child)
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (buffers : ArithmeticState)
    {old : EncodedUpdate} (input : ChildInputArrays buffers n m φ G old)
    (metadata : ∀ j : Fin 9, s.machine.nm (metadataHead (atContext s.machine 1)+j.val) =
      buffers.nr (childMetadataRegisters[j.val]'j.isLt))
    (saved : buffers.nr 54 = target) (floor : buffers.nr 56 = s.machine.nr 56)
    (nat : buffers.nm = s.machine.nm) (real : buffers.rm = s.machine.rm)
    (separateN : buffers.nr 17+buffers.nr 21 ≤ buffers.nr 19)
    (separateR : buffers.nr 18+buffers.nr 22 ≤ buffers.nr 20)
    (roomN : buffers.nr 19+4 ≤ buffers.nr 56) (roomR : buffers.nr 20+1 ≤ buffers.nr 56)
    (fits : 1 < 2^s.machine.nr 2)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2),
    let ticks := (2*before.length+3)+(3+((if add then 41 else 24)+
      (24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1))))
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
    t.machine.pc = target ∧ activeChildState t.machine child.pc = child ∧
    ChildInputArrays t.machine n m φ G t.message ∧ ChildLogConfigured t.machine ∧
    t.machine.nr 1 = 1 ∧ t.machine.nr 1 < 2^t.machine.nr 2 ∧
    (∀ j, j ∈ ([2,38,41,56,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ i, i < buffers.nr 19 ∨ buffers.nr 19+4 ≤ i → t.machine.nm i = s.machine.nm i) ∧
    (∀ i ≠ buffers.nr 20, t.machine.rm i = s.machine.rm i) ∧
    (∀ j, 17 ≤ j → j ≤ 22 → t.machine.nr j = buffers.nr j) ∧
    let deliverTicks := 3+((if add then 41 else 24)+
      (24+regs.length*(4*s.machine.nr 2+11)+((if add then 7 else 3)+1)))
    let delivery := (onlineStep P n m 0 T ε G false S ω)^[deliverTicks] s
    delivery.machine.pc = resumePre.length ∧ delivery.done = false ∧ delivery.machine.halted = false ∧
      delivery.machine.nr 1 = 1 ∧ delivery.history.2.2 = s.history.2.2 ∧
      ChildInputArrays delivery.machine n m φ G s.message ∧ delivery.machine.nr 54 = target ∧
      t.machine.rr 62 = s.machine.rr 62) :=
  ⟨@schedulerPublish_deliverRoot,
    @schedulerPublish_resumeRoot⟩

#print axioms solution
