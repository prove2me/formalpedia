-- Prove2me | Definitions.hex_a3.hex_4c.Def_AdaptiveRefresh_Main_Reduction_SchedulerMountedCommitPrefix
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerMountedCommitPrefix
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-17T00:59:35.929485+00:00
-- url     : https://prove2.me/theorems/a34c8b45-5e88-5609-8a7d-41888be537bb
-- title:
--   Mounted child reconciliation certificates
-- statement:
--   Record the state and checked propositions used in the mounted edit replay.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_e1.hex_ef.Def_AdaptiveRefresh_Main_Reduction_SchedulerMountedEditsState

section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.defProp false
open VehicleRoutingSurvey.Routing
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private readIndexedRow from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
open private ledgerEraseRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
open private ledgerInsertRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
open private encodeLoggedStore from Definitions.hex_a6.hex_16.Def_AdaptiveRefresh_Main_Reduction_SchedulerStoreLog
open private naturalDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private realDestination from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open AdaptiveRefresh.Main.RAMImplementation
open private destination from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
open private slotAddressOfRegister from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private relocateKernel from Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
open private wasRemoved from Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization

namespace AdaptiveRefresh.Main.Reduction

abbrev scheduler_child_commit_proposition_1 : Prop :=
  (∀ (P pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (n m T childPC : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (schedulerParkCode pre.length regs).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (fits : s.machine.nr 1 < 2^s.machine.nr 2)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (room : metadataHead s.machine+9 ≤ s.machine.nr 56),
    let ticks := regs.length*(4*s.machine.nr 2+11)+24
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+14*regs.length+24 ∧ t.machine.halted = false ∧
    StoredChild regs t.machine (activeChildState s.machine childPC) ∧
    (∀ j : Fin 9, t.machine.nm (metadataHead s.machine+j.val) = s.machine.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 17 ≤ j → t.machine.nr j = s.machine.nr j) ∧
    (∀ i < s.machine.nr 56, i < metadataHead s.machine ∨ metadataHead s.machine+9 ≤ i →
      t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    (∀ i, 0 < s.machine.nr 1 → (∀ k, i ≠ 8*k+5) →
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) 0 i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) 0 i) ∧
    (∀ i, 0 < s.machine.nr 1 →
      let a := ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) i
      a < s.machine.nr 40 → t.machine.nm a = s.machine.nm a) ∧
    (∀ ctx < 2^s.machine.nr 2, ctx ≠ s.machine.nr 1 → 0 < ctx → ∀ i,
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i))

abbrev scheduler_child_commit_proposition_2 : Prop :=
  (∀ (pre post : List ArithmeticInstruction) (dispatch childPC : ℕ)
    (s : ArithmeticState) (row : ℕ → ℕ → Option Edge) (nodes : ℕ → List ℕ) (parents : List ℕ)
    (pc : s.pc = pre.length+108) (live : s.halted = false) (book : SchedulerLedgerContents s row nodes)
    (allocated : 2 ≤ s.nr 1 ∧ s.nr 1 < s.nr 59) (fits : s.nr 59 ≤ 2^s.nr 2)
    (ledgerStride : s.nr 41 = 8*2^s.nr 2) (childStride : s.nr 61 = 2*2^s.nr 2)
    (head : s.nr 45 = ledgerRowAddress (s.nr 2) (s.nr 56) (s.nr 1) 0 0)
    (height : s.nr 36 = (readOutput (activeChildState s childPC)).length)
    (arrays : ChildArray s.nm (s.nr 19+4) parents.length parents)
    (arrayRoom : s.nr 19+4+parents.length ≤ s.nr 56)
    (separated : 3*(s.nm 0+1) < s.nr 19+4) (space : 3*(s.nm 0+1) < s.nr 56)
    (vertices : ∀ i (hi : i < (readOutput (activeChildState s childPC)).length),
      let e := (readOutput (activeChildState s childPC))[i]'hi
      e.u < parents.length ∧ e.v < parents.length),
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    let value := ((readOutput (activeChildState s childPC))[s.nr 34]?).bind (projectLedgerEdge parents)
    let nextRows := Function.update row (s.nr 1) (Function.update (row (s.nr 1)) (s.nr 34) value)
    ∃ ticks ≤ 28*s.nr 2+197, ∃ newNodes,
      let t := f^[ticks] s
      t.pc = pre.length+(if s.nr 51 = 0 then 51 else 54) ∧
      t.halted = false ∧ t.nr 8 = 0 ∧ t.nr 52 = s.nr 52+(if s.nr 51 = 0 then 1 else 0) ∧
      t.nm 0 ≤ s.nm 0+1 ∧ SchedulerLedgerContents t nextRows newNodes ∧ PackedLedgerFrame s t (s.nm 0+1) ∧
      (∀ j, j ∈ ([1,2,19,27,28,34,35,36,37,38,39,40,41,45,51,56,57,58,59,60,61] : List ℕ) →
        t.nr j = s.nr j))

abbrev scheduler_child_commit_proposition_3 : Prop :=
  (∀ (pre post : List ArithmeticInstruction) (dispatch childPC slots rowCap : ℕ)
    (s old : ArithmeticState) (baseRows : ℕ → ℕ → Option Edge) (parents : List ℕ) (log : List (Bool × ℕ))
    (nodes : ℕ → List ℕ) (book : SchedulerLedgerContents s baseRows nodes)
    (pc : s.pc = pre.length) (live : s.halted = false)
    (past : baseRows (s.nr 1) = fun i => (readOutput old)[i]?.bind (projectLedgerEdge parents))
    (trace : ChildStoreTrace old log (activeChildState s childPC)) (oldHeight : s.nr 37 = old.nm 0)
    (first : ℕ) (logBase : s.nr 38 = ledgerLogAddress (s.nr 2) (s.nr 56) first)
    (logEnd : s.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) (first+log.length))
    (logData : ∀ i : Fin log.length,
      s.nm (ledgerLogAddress (s.nr 2) (s.nr 56) (first+i.val)) = encodeLoggedStore log[i])
    (capBits : rowCap ≤ 2^s.nr 2) (oldCap : old.nm 0 ≤ rowCap)
    (slot : 2 ≤ s.nr 1 ∧ s.nr 1 < s.nr 59) (bits : s.nr 59 ≤ 2^s.nr 2) (slotsFit : s.nr 1 < slots)
    (uniform : ∀ ctx i, (baseRows ctx i).isSome = true → ctx < slots ∧ i < rowCap)
    (capacity : (readOutput (activeChildState s childPC)).length ≤ rowCap)
    (ledgerStride : s.nr 41 = 8*2^s.nr 2) (childStride : s.nr 61 = 2*2^s.nr 2)
    (labels : ChildArray s.nm (s.nr 19+4) parents.length parents)
    (arrayRoom : s.nr 19+4+parents.length ≤ s.nr 56)
    (separated : 3*(slots*rowCap+1) < s.nr 19+4) (space : 3*(slots*rowCap+1) < s.nr 56)
    (vertices : ∀ i (hi : i < (readOutput (activeChildState s childPC)).length),
      let e := (readOutput (activeChildState s childPC))[i]'hi
      e.u < parents.length ∧ e.v < parents.length),
    let f := arithmeticStep (pre ++ schedulerReconcileCode pre.length dispatch ++ post)
    let oldHeight := old.nm 0
    let newHeight := (activeChildState s childPC).nm 0
    let gap := max oldHeight newHeight-min oldHeight newHeight
    let rowCost := 28*s.nr 2+197
    let quotient := 1+(s.nr 2+4)*(11+4*(s.nr 2+4))
    let rows i := ((readOutput (activeChildState s childPC))[i]?).bind (projectLedgerEdge parents)
    ∃ ticks ≤ 12*s.nr 2+46+gap*(3+rowCost)+log.length*(23+2*quotient+rowCost), ∃ nodes,
      let t := f^[ticks] s
      t.pc = dispatch ∧ t.halted = false ∧ t.nr 1 = 1 ∧ t.nr 12 = s.nr 61 ∧
      SchedulerLedgerContents t (Function.update baseRows (s.nr 1) rows) nodes ∧
      PackedLedgerFrame s t (slots*rowCap+1) ∧
      (∀ j, j ∈ ([2,19,27,28,38,40,41,56,57,58,59,60,61] : List ℕ) → t.nr j = s.nr j))

abbrev scheduler_child_commit_proposition_4 : Prop :=
  (∀ (P pre post : OnlineProgram)
    (dispatch childPC slots rowCap n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (old : ArithmeticState) (baseRows : ℕ → ℕ → Option Edge)
    (parents : List ℕ) (log : List (Bool × ℕ))
    (nodes : ℕ → List ℕ) (book : SchedulerLedgerContents s.machine baseRows nodes)
    (layout : P = pre ++ (schedulerReconcileCode pre.length dispatch).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (past : baseRows (s.machine.nr 1) = fun i => (readOutput old)[i]?.bind (projectLedgerEdge parents))
    (trace : ChildStoreTrace old log (activeChildState s.machine childPC)) (oldHeight : s.machine.nr 37 = old.nm 0)
    (logStart : ArithmeticState) (logSegment : ChildLogSegment logStart s.machine log)
    (logBase : logStart.nr 40 = s.machine.nr 38) (logBits : logStart.nr 2 = s.machine.nr 2)
    (logFloor : logStart.nr 56 = s.machine.nr 56)
    (capBits : rowCap ≤ 2^s.machine.nr 2) (oldCap : old.nm 0 ≤ rowCap)
    (slot : 2 ≤ s.machine.nr 1 ∧ s.machine.nr 1 < s.machine.nr 59)
    (bits : s.machine.nr 59 ≤ 2^s.machine.nr 2) (slotsFit : s.machine.nr 1 < slots)
    (uniform : ∀ ctx i, (baseRows ctx i).isSome = true → ctx < slots ∧ i < rowCap)
    (capacity : (readOutput (activeChildState s.machine childPC)).length ≤ rowCap)
    (ledgerStride : s.machine.nr 41 = 8*2^s.machine.nr 2) (childStride : s.machine.nr 61 = 2*2^s.machine.nr 2)
    (labels : ChildArray s.machine.nm (s.machine.nr 19+4) parents.length parents)
    (arrayRoom : s.machine.nr 19+4+parents.length ≤ s.machine.nr 56)
    (separated : 3*(slots*rowCap+1) < s.machine.nr 19+4) (space : 3*(slots*rowCap+1) < s.machine.nr 56)
    (vertices : ∀ i (hi : i < (readOutput (activeChildState s.machine childPC)).length),
      let e := (readOutput (activeChildState s.machine childPC))[i]'hi
      e.u < parents.length ∧ e.v < parents.length),
    let gap := max (old.nm 0) ((activeChildState s.machine childPC).nm 0) -
      min (old.nm 0) ((activeChildState s.machine childPC).nm 0)
    let rowCost := 28*s.machine.nr 2+197
    let quotient := 1+(s.machine.nr 2+4)*(11+4*(s.machine.nr 2+4))
    let rows i := ((readOutput (activeChildState s.machine childPC))[i]?).bind (projectLedgerEdge parents)
    ∃ ticks ≤ 12*s.machine.nr 2+46+gap*(3+rowCost)+log.length*(23+2*quotient+rowCost), ∃ nodes,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = dispatch ∧ t.machine.halted = false ∧ t.machine.nr 1 = 1 ∧ t.machine.nr 12 = s.machine.nr 61 ∧
      SchedulerLedgerContents t.machine (Function.update baseRows (s.machine.nr 1) rows) nodes ∧
      PackedLedgerFrame s.machine t.machine (slots*rowCap+1) ∧
      (∀ j, j ∈ ([2,19,27,28,38,40,41,56,57,58,59,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j))

abbrev scheduler_child_commit_proposition_5 : Prop :=
  (∀ (P pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (dispatch childPC slots rowCap n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (old : ArithmeticState) (baseRows : ℕ → ℕ → Option Edge)
    (parents : List ℕ) (log : List (Bool × ℕ)) (nodes : ℕ → List ℕ)
    (book : SchedulerLedgerContents s.machine baseRows nodes)
    (layout : P = pre ++ (schedulerParkCode pre.length regs).map .core ++
      (schedulerReconcileCode (pre.length+14*regs.length+24) dispatch).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (metadataRoom : metadataHead s.machine+9 ≤ s.machine.nr 56)
    (metadataOutput : 3*(slots*rowCap+1) < metadataHead s.machine)
    (past : baseRows (s.machine.nr 1) = fun i => (readOutput old)[i]?.bind (projectLedgerEdge parents))
    (trace : ChildStoreTrace old log (activeChildState s.machine childPC)) (oldHeight : s.machine.nr 37 = old.nm 0)
    (logStart : ArithmeticState) (logSegment : ChildLogSegment logStart s.machine log)
    (logBase : logStart.nr 40 = s.machine.nr 38) (logBits : logStart.nr 2 = s.machine.nr 2)
    (logFloor : logStart.nr 56 = s.machine.nr 56)
    (capBits : rowCap ≤ 2^s.machine.nr 2) (oldCap : old.nm 0 ≤ rowCap)
    (slot : 2 ≤ s.machine.nr 1 ∧ s.machine.nr 1 < s.machine.nr 59)
    (bits : s.machine.nr 59 ≤ 2^s.machine.nr 2) (slotsFit : s.machine.nr 1 < slots)
    (uniform : ∀ ctx i, (baseRows ctx i).isSome = true → ctx < slots ∧ i < rowCap)
    (capacity : (readOutput (activeChildState s.machine childPC)).length ≤ rowCap)
    (ledgerStride : s.machine.nr 41 = 8*2^s.machine.nr 2) (childStride : s.machine.nr 61 = 2*2^s.machine.nr 2)
    (labels : ChildArray s.machine.nm (s.machine.nr 19+4) parents.length parents)
    (arrayRoom : s.machine.nr 19+4+parents.length ≤ s.machine.nr 56)
    (arrayAvoid : s.machine.nr 19+4+parents.length ≤ metadataHead s.machine ∨
      metadataHead s.machine+9 ≤ s.machine.nr 19+4)
    (separated : 3*(slots*rowCap+1) < s.machine.nr 19+4)
    (vertices : ∀ i (hi : i < (readOutput (activeChildState s.machine childPC)).length),
      let e := (readOutput (activeChildState s.machine childPC))[i]'hi
      e.u < parents.length ∧ e.v < parents.length),
    let gap := max (old.nm 0) ((activeChildState s.machine childPC).nm 0) -
      min (old.nm 0) ((activeChildState s.machine childPC).nm 0)
    let rowCost := 28*s.machine.nr 2+197
    let quotient := 1+(s.machine.nr 2+4)*(11+4*(s.machine.nr 2+4))
    let parkTicks := regs.length*(4*s.machine.nr 2+11)+24
    let rows i := ((readOutput (activeChildState s.machine childPC))[i]?).bind (projectLedgerEdge parents)
    ∃ ticks ≤ parkTicks+(12*s.machine.nr 2+46+gap*(3+rowCost)+log.length*(23+2*quotient+rowCost)), ∃ nodes,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = dispatch ∧ t.machine.halted = false ∧ t.machine.nr 1 = 1 ∧ t.machine.nr 12 = s.machine.nr 61 ∧
      SchedulerLedgerContents t.machine (Function.update baseRows (s.machine.nr 1) rows) nodes ∧
      StoredChild regs (atContext t.machine (s.machine.nr 1)) (activeChildState s.machine childPC) ∧
      (∀ j : Fin 9, t.machine.nm (metadataHead s.machine+j.val) = s.machine.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
      (∀ (ctx : ℕ), ctx < 2^s.machine.nr 2 → 0 < ctx → ctx ≠ s.machine.nr 1 → ∀ (i : ℕ),
        contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
          contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
        contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
          contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i) ∧
      (∀ i, (∀ k, i ≠ 8*k+1 ∧ i ≠ 8*k+3 ∧ i ≠ 8*k+5) →
        contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i =
          contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i) ∧
      (∀ i, 3*(slots*rowCap+1) < i → i < s.machine.nr 56 →
        i < metadataHead s.machine ∨ metadataHead s.machine+9 ≤ i →
        t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
      (∀ j, j ∈ ([2,19,27,28,38,40,41,56,57,58,59,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j))

abbrev scheduler_child_commit_proposition_6 : Prop :=
  (∀ {slots rowCap : ℕ} {s t : ArithmeticState}
    (frame : SchedulerPrivateCommitFrame slots rowCap s t) (key : ℕ),
    t.nm (pieceContextAddress t key) = s.nm (pieceContextAddress s key))

end AdaptiveRefresh.Main.Reduction
end


