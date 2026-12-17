-- Prove2me | Definitions.hex_f9.hex_99.Def_AdaptiveRefresh_Main_Reduction_SchedulerMountedEditsReplayPrefix
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerMountedEditsReplayPrefix
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-17T00:57:12.068117+00:00
-- url     : https://prove2.me/theorems/f9995ecd-b02f-5e46-80ad-6311ca5897bd
-- title:
--   Mounted edit replay certificates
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

abbrev scheduler_mounted_edit_proposition_1 : Prop :=
  (∀ (s : ArithmeticState) (key index : ℕ),
    frameRemovalAddress (s.nr 2) (s.nr 56) key ≠ pieceDirectoryAddress s index)

abbrev scheduler_mounted_edit_proposition_2 : Prop :=
  (∀ (s : ArithmeticState) (key nodeSlot row field i ctx cell : ℕ)
    (active : 0 < ctx) (fits : ctx < 2^s.nr 2),
    let a := frameRemovalAddress (s.nr 2) (s.nr 56) key
    a ≠ pieceDirectoryAddress s i ∧
    a ≠ ledgerRowAddress (s.nr 2) (s.nr 56) nodeSlot row field ∧
    a ≠ ledgerOwnerAddress (s.nr 2) (s.nr 56) i ∧
    a ≠ ledgerLogAddress (s.nr 2) (s.nr 56) i ∧
    a ≠ contextAddress (s.nr 2) ctx (s.nr 56+cell))

abbrev scheduler_mounted_edit_proposition_3 : Prop :=
  (∀ (P pre post : OnlineProgram) (before after : List ℕ) (target n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (resumeDispatchCode pre.length (before++target::after)).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (saved : s.machine.nr 54 = target) (smaller : ∀ address ∈ before, address < target),
    let ticks := 2*before.length+3
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = target ∧ t.machine.halted = false ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ j ≠ 55, t.machine.nr j = s.machine.nr j))

abbrev scheduler_mounted_edit_proposition_4 : Prop :=
  (∀ (P pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (child : ArithmeticState)
    (layout : P = pre ++ (schedulerMountCode pre.length regs).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (stored : StoredChild regs s.machine child) (supported : RegistersSupported regs (activeChildState s.machine 0)),
    let ticks := 24+regs.length*(4*s.machine.nr 2+11)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+24+14*regs.length ∧ t.machine.halted = false ∧ activeChildState t.machine child.pc = child ∧
    (∀ j : Fin 9, t.machine.nr (childMetadataRegisters[j.val]'j.isLt) = s.machine.nm (metadataHead s.machine+j.val)) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 10 ≤ j ∧ j < 64 → j ∉ childMetadataRegisters → t.machine.nr j = s.machine.nr j) ∧
    t.machine.rr 62 = s.machine.rr 62)

abbrev scheduler_mounted_edit_proposition_5 : Prop :=
  (∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre childDeletionCode post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    {cn cm : ℕ} {η : ℝ} {birth : Graph} {message : EncodedUpdate}
    (input : ChildInputArrays s.machine cn cm η birth message)
    (separate : s.machine.nr 17+s.machine.nr 21 ≤ s.machine.nr 19) (room : s.machine.nr 19+2 ≤ s.machine.nr 56),
    let t := (onlineStep P n m 0 T ε G false S ω)^[6] s
    t = {s with machine := t.machine,work := s.work+6} ∧ t.machine.pc = pre.length+6 ∧ t.machine.halted = false ∧
    ChildInputArrays t.machine cn cm η birth ([1,s.machine.nr 15],[]) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ i, i < s.machine.nr 19 ∨ s.machine.nr 19+2 ≤ i → t.machine.nm i = s.machine.nm i) ∧
    (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 23 → j ≠ 24 → t.machine.nr j = s.machine.nr j))

abbrev scheduler_mounted_edit_proposition_6 : Prop :=
  (∀ {P pre post : OnlineProgram} {before after : List ℕ} {target n m T : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape} {s : InteractionState}
    (layout : P = pre ++ (resumeDispatchCode pre.length (before++target::after)).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (saved : s.machine.nr 54 = target) (ordered : ∀ j ∈ before, j < target),
    let step := onlineStep P n m 0 T ε G false S ω
    let ticks := 2*before.length+3
    (step^[ticks] s).history.2.2 = s.history.2.2 ∧
      ∀ i < ticks, let q := step^[i] s
        pre.length ≤ q.machine.pc ∧
          q.machine.pc < pre.length+(resumeDispatchCode pre.length (before++target::after)).length)

abbrev scheduler_mounted_edit_proposition_7 : Prop :=
  (∀ {P : OnlineProgram} {bits savedRegs eraseStart eraseEnd resumeStart n m T mount selected slots root piece : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape} {s : InteractionState}
    {unread : Fin (slots+1) → BucketTape}
    (trace : SchedulerEraseMountTrace P bits savedRegs eraseStart eraseEnd resumeStart n m T mount selected ε G S ω s)
    (header : BernsteinQuiet P slots n m T ε G S (s,unread) (4*bits+38) [root,piece,resumeStart])
    (rootBefore : root < eraseStart) (rootBeforePiece : root < piece) (pieceAfter : eraseEnd ≤ piece)
    (beforeResume : piece < resumeStart),
    BernsteinQuiet P slots n m T ε G S (s,unread) (schedulerEraseDeliveryTicks bits savedRegs)
      [root,piece,resumeStart] ∧
    BernsteinQuiet P slots n m T ε G S (s,unread) mount [root,piece] ∧
    ∀ i < mount, let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1
      q.machine.pc = resumeStart → q.machine.nr 1 = selected)

abbrev scheduler_mounted_edit_proposition_8 : Prop :=
  (∀ (slots decomposition piece : ℕ) (P : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    (s : InteractionState) (yields seen : Fin (slots+1) → ℕ) (ticks start stop : ℕ)
    (selected : Fin (slots+1)) (rootOutside : decomposition < start ∨ stop ≤ decomposition)
    (pieceOutside : piece < start ∨ stop ≤ piece),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    let state i := (routed^[i] (s,unreadActivationTapes full seen)).1
    let monitor := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P) (fun p => schedulerActiveSlot slots p.1)
      (monitorScheduler slots decomposition piece advance) full
    (∀ i < ticks, start ≤ (state i).machine.pc ∧ (state i).machine.pc < stop) →
    ((state ticks).machine.pc = decomposition ∨ (state ticks).machine.pc = piece) →
    schedulerActiveSlot slots (state ticks) = selected →
    (monitor^[ticks+1] ((s,yields),seen)).1.2 = Function.update yields selected (yields selected+1))

abbrev scheduler_mounted_edit_proposition_9 : Prop :=
  (∀ (P pre post resumePre resumePost : OnlineProgram)
    (before after : List ℕ) (target n m T cn cm : ℕ) (regs : List (Bool × ℕ)) (ε η : ℝ)
    (G birth : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (child : ArithmeticState)
    (layout : P = pre ++ schedulerEraseCode pre.length resumePre.length regs ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (slot : ℕ) (lookup : s.machine.nm (pieceContextAddress s.machine (s.machine.nr 27)) = slot)
    (allocated : 0 < slot ∧ slot < 2^s.machine.nr 2)
    (stored : StoredChild regs (atContext s.machine slot) child)
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (buffers : ArithmeticState)
    {old : EncodedUpdate} (input : ChildInputArrays buffers cn cm η birth old)
    (metadata : ∀ j : Fin 9, s.machine.nm (metadataHead (atContext s.machine slot)+j.val) =
      buffers.nr (childMetadataRegisters[j.val]'j.isLt))
    (saved : buffers.nr 54 = target) (floor : buffers.nr 56 = s.machine.nr 56)
    (nat : buffers.nm = s.machine.nm) (real : buffers.rm = s.machine.rm)
    (separate : buffers.nr 17+buffers.nr 21 ≤ buffers.nr 19) (room : buffers.nr 19+2 ≤ buffers.nr 56)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2),
    let deliveryTicks := (4*s.machine.nr 2+13)+(6+((24+regs.length*(4*s.machine.nr 2+11))+(4*s.machine.nr 2+13)))
    let delivery := (onlineStep P n m 0 T ε G false S ω)^[deliveryTicks] s
    (delivery.machine.pc = resumePre.length ∧ delivery.done = false ∧ delivery.machine.halted = false ∧
      delivery.machine.nr 1 = slot ∧ ChildInputArrays delivery.machine cn cm η birth ([1,s.machine.nr 15],[]) ∧
      delivery.history.2.2 = s.history.2.2 ∧ delivery.machine.nr 54 = target) ∧
    (P = resumePre ++ (resumeDispatchCode resumePre.length (before++target::after)).map .core ++ resumePost →
      (∀ address ∈ before, address < target) →
    let ticks := (2*before.length+3)+((4*s.machine.nr 2+13)+(6+
      ((24+regs.length*(4*s.machine.nr 2+11))+(4*s.machine.nr 2+13))))
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = target ∧ t.machine.halted = false ∧
    activeChildState t.machine child.pc = child ∧
    ChildInputArrays t.machine cn cm η birth ([1,s.machine.nr 15],[]) ∧ ChildLogConfigured t.machine ∧
    t.machine.nr 40 = t.machine.nr 38 ∧
    t.machine.nr 37 = (readOutput child).length ∧ t.machine.nr 1 = slot ∧ t.machine.nr 2 = s.machine.nr 2 ∧
    t.machine.nr 19 = buffers.nr 19 ∧
    (∀ j, j ∈ ([28,38,41,56,57,58,59,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ i, i < buffers.nr 19 ∨ buffers.nr 19+2 ≤ i → t.machine.nm i = s.machine.nm i) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.rr 62 = s.machine.rr 62 ∧
    (∀ j, 17 ≤ j → j ≤ 22 → t.machine.nr j = buffers.nr j)))

abbrev scheduler_mounted_edit_proposition_10 : Prop :=
  (∀ {regs : List (Bool × ℕ)}
    {entry childPC bits floor : ℕ} {rows : Graph} {scan : FrameScanState}
    {edit : PieceEdit} {rest : List PieceEdit} {s : InteractionState}
    (ready : SchedulerPassInvariant regs entry childPC bits 1 floor rows scan (edit::rest) s)
    (key : ℕ) (liveEdit : (∃ id, edit = .eraseEdge key id) ∨ ∃ parents edges, edit = .create key parents edges)
    (ranks : scan.ranks = fun k => lastRemovalRank k (edit::rest)) (survives : .remove key ∉ rest),
    scan.ranks key = 0 ∧ s.machine.nm (frameRemovalAddress bits floor key) = 0)

abbrev scheduler_mounted_edit_proposition_11 : Prop :=
  (∀ (P replayPre replayPost birthPre birthPost : OnlineProgram)
    (publish erase entry childPC bits floor n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (scan : FrameScanState)
    (key : ℕ) (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (replayLayout : P = replayPre ++ (schedulerFrameReplayCode replayPre.length publish erase birthPre.length).map .core ++ replayPost)
    (birthLayout : P = birthPre ++ schedulerBirthLaunchCode birthPre.length entry regs ++ birthPost)
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.create key parents edges::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (space : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor)
    (positive : 2 ≤ s.machine.nr 59) (fits : s.machine.nr 59 < 2^bits)
    (freshNat : contextBankView s.machine.nm floor bits (s.machine.nr 59) = fun _ => 0)
    (freshReal : contextBankView s.machine.rm floor bits (s.machine.nr 59) = fun _ => 0)
    (support : RegistersSupported regs
      (activeChildState ((onlineStep P n m 0 T ε G false S ω)^[4*bits+48] s).machine 0))
    (strength : ℝ)
    (strengthAtHeader : ((onlineStep P n m 0 T ε G false S ω)^[4*bits+48] s).machine.rr 62 = strength)
    (usesStrength : (true,2000) ∈ regs)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits) (rootFits : 1 < 2^bits)
    (outputRoom : 3*s.machine.nm 0 < s.machine.nr 58),
    let ticks := 4*bits+48+(((regs.length+1)*(4*bits+11)+4)+
      ((12*bits+45)+(7*parents.length+26*edges.length+43)))
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = entry ∧ t.machine.halted = false ∧
    activeChildState t.machine 0 = {({} : ArithmeticState) with rr := Function.update (fun _ => 0) 2000 strength} ∧
    ChildInputArrays t.machine parents.length edges.length (s.machine.rm (s.machine.nr 57)) edges ([],[]) ∧
    ChildLogConfigured t.machine ∧ t.machine.nr 40 = t.machine.nr 38 ∧ t.machine.nr 1 = s.machine.nr 59 ∧ t.machine.nr 2 = bits ∧
    t.machine.nr 59 = s.machine.nr 59+1 ∧ t.machine.nr 37 = 0 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1) ∧
    t.machine.nr 60 = frameRecordCount rest ∧ t.machine.nr 58 = s.machine.nr 58+childInputCells parents.length edges.length ∧
    ChildArray t.machine.nm (t.machine.nr 19+4) parents.length parents ∧
    t.machine.nr 19+4+parents.length ≤ floor ∧ s.machine.nr 58 ≤ t.machine.nr 19 ∧
    SchedulerLedgerContents t.machine ready.pieces.rows (Function.update ready.pieces.nodes (s.machine.nr 59) []) ∧
    (∀ j, j ∈ ([38,41,56,57,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ k, t.machine.nm (pieceContextAddress t.machine k) = Function.update ready.pieces.slot key (s.machine.nr 59) k) ∧
    (∀ k, t.machine.nm (frameRemovalAddress bits floor k) = s.machine.nm (frameRemovalAddress bits floor k)) ∧
    (∀ ctx < 2^bits, 0 < ctx → ctx ≠ s.machine.nr 59 → ∀ i,
      contextBankView t.machine.nm floor bits ctx i = contextBankView s.machine.nm floor bits ctx i ∧
      contextBankView t.machine.rm floor bits ctx i = contextBankView s.machine.rm floor bits ctx i) ∧
    (∀ i < s.machine.nr 58, t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    SchedulerMountedEdit bits floor rows rest s t ticks ∧ t.machine.rr 62 = s.machine.rr 62 ∧
    SchedulerBirthInputBlock (s.machine.nr 58) (s.machine.nr 58+childInputCells parents.length edges.length)
      parents.length t.machine)

abbrev scheduler_mounted_edit_proposition_12 : Prop :=
  (∀ (P replayPre replayPost erasePre erasePost resumePre resumePost : OnlineProgram)
    (before after : List ℕ) (target publish birth childPC bits floor n m T : ℕ) (regs : List (Bool × ℕ))
    (ε η : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (scan : FrameScanState)
    (batch : PieceBatch) (id : ℕ) (rest : List PieceEdit) (s : InteractionState)
    (replayLayout : P = replayPre ++ (schedulerFrameReplayCode replayPre.length publish erasePre.length birth).map .core ++ replayPost)
    (eraseLayout : P = erasePre ++ schedulerEraseCode erasePre.length resumePre.length regs ++ erasePost)
    (resumeLayout : P = resumePre ++ (resumeDispatchCode resumePre.length (before++target::after)).map .core ++ resumePost)
    (ordered : ∀ address ∈ before, address < target)
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.eraseEdge batch.start.key id::rest) s)
    (member : batch ∈ scan.batches)
    (clear : s.machine.nm (frameRemovalAddress bits floor batch.start.key) = 0)
    (support : RegistersSupported regs (activeChildState ((onlineStep P n m 0 T ε G false S ω)^[4*bits+38] s).machine 0))
    (buffers : ArithmeticState) (bufferIdentity : buffers = ready.pieces.buffers batch.start.key)
    {old : EncodedUpdate} (input : ChildInputArrays buffers batch.start.parent.length batch.start.live.length η batch.start.live old)
    (continuation : buffers.nr 54 = target)
    (separate : buffers.nr 17+buffers.nr 21 ≤ buffers.nr 19)
    (room : buffers.nr 19+2 ≤ floor) (safe : 3*s.machine.nm 0 < buffers.nr 19)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits),
    let child := (ready.pieces.paused batch.start.key).machine
    let ctx := ready.pieces.slot batch.start.key
    let ticks := 4*bits+38+((2*before.length+3)+((4*bits+13)+(6+
      ((24+regs.length*(4*bits+11))+(4*bits+13)))))
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = target ∧ t.machine.halted = false ∧
    activeChildState t.machine child.pc = child ∧
    ChildInputArrays t.machine batch.start.parent.length batch.start.live.length η batch.start.live ([1,id],[]) ∧
    ChildLogConfigured t.machine ∧ t.machine.nr 40 = t.machine.nr 38 ∧ t.machine.nr 37 = child.nm 0 ∧ t.machine.nr 1 = ctx ∧
    t.machine.nr 2 = bits ∧ t.machine.nr 19 = buffers.nr 19 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1) ∧
    t.machine.nr 60 = frameRecordCount rest ∧
    SchedulerLedgerContents t.machine ready.pieces.rows ready.pieces.nodes ∧
    (∀ j, j ∈ ([38,41,56,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ i, i < buffers.nr 19 ∨ buffers.nr 19+2 ≤ i → t.machine.nm i = s.machine.nm i) ∧ t.machine.rm = s.machine.rm ∧
    SchedulerMountedEdit bits floor rows rest s t ticks ∧
    let deliveryTicks := ((4*bits+13)+(6+((24+regs.length*(4*bits+11))+(4*bits+13))))+(4*bits+38)
    let delivery := (onlineStep P n m 0 T ε G false S ω)^[deliveryTicks] s
    (delivery.machine.pc = resumePre.length ∧ delivery.done = false ∧ delivery.machine.halted = false ∧
      delivery.machine.nr 1 = ctx ∧ delivery.history.2.2 = s.history.2.2 ∧
      ChildInputArrays delivery.machine batch.start.parent.length batch.start.live.length η batch.start.live ([1,id],[])) ∧
    t.machine.rr 62 = s.machine.rr 62 ∧
    (∀ j, 17 ≤ j → j ≤ 22 → t.machine.nr j = buffers.nr j) ∧
    SchedulerEraseMountTrace P bits regs.length erasePre.length
      (erasePre.length+(schedulerEraseCode erasePre.length resumePre.length regs).length)
      resumePre.length n m T ticks ctx ε G S ω s)

end AdaptiveRefresh.Main.Reduction
end


