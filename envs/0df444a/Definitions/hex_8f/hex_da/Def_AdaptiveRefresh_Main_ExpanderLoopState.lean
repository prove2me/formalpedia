-- Prove2me | Definitions.hex_8f.hex_da.Def_AdaptiveRefresh_Main_ExpanderLoopState
-- name    : AdaptiveRefresh_Main_ExpanderLoopState
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-12T23:52:07.784598+00:00
-- url     : https://prove2.me/theorems/8fda0694-e825-5d31-af8f-70b4e3426210
-- title:
--   Public checkpoint state of the decremental expander coordinator
-- statement:
--   The checkpoint keeps the active phase, the RAM state at its public yield, the first work charge, and the ledger of graph deletions and retired phases. It also records the untouched tape and memory of each future slot and the alignment with the current child.
-- source:
--   https://arxiv.org/pdf/2612.15095#page=7

import Definitions.hex_1b.hex_c6.Def_AdaptiveRefresh_Main_ExpanderCoordinatorInterface

set_option autoImplicit false

open MeasureTheory Filter VehicleRoutingSurvey.Routing
open scoped ENNReal BigOperators Topology

namespace AdaptiveRefresh.Main.Reduction

/-- The count-carrying execution used by the induced child response.
The two counters record visible callbacks and draws for each phase. -/
noncomputable def expanderDeliveryTrace {slots : ℕ} (callback : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (eps : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots + 1) → BucketTape) (ticks : ℕ) :
    (InteractionState × (Fin (slots + 1) → ℕ)) × (Fin (slots + 1) → ℕ) :=
  let advance s x := onlineStep P n m 0 T eps G true S (fun _ => x) s
  let next := routedReadStep (Prod.fst ⁻¹' schedulerDrawStates P)
    (fun p => schedulerActiveSlot slots p.1) (monitorScheduler slots callback callback advance) tapes
  next^[ticks] ((({G := G} : InteractionState), fun _ => 0), fun _ => 0)

def expanderRestartRegisters : List (Bool × ℕ) :=
  switchRegistersWithStrength (exactStorageOnlineProgram ++ expanderRestartScanChild)
    (configurableAdditiveProgram 2000 2001)

def expanderCoordinatorTargets (D q K : ℕ) : List ℕ :=
  let A := expanderCoordinatorAddresses D q K
  expanderResumeTargets A.sampledChild (configurableAdditiveProgram 2000 2001) ++
    expanderResumeTargets A.exactChild exactStorageOnlineProgram

def expanderCoordinatorClippedTarget (D q K : ℕ) : ℕ :=
  schedulerChildEntry (expanderCoordinatorAddresses D q K).sampledChild
    (configurableAdditiveProgram 2000 2001) ((exactEntryPrefix 0).length + exactStorageYieldAddress + 1)

def expanderPublishedFrame (B : ResourceBounds) (n m j firstWork : ℕ)
    (eps phi rho eta : ℝ) (o : Snapshot) : Prop :=
  ExpanderInputs n phi rho o.G ∧ ExpanderPhaseFrame n phi rho eta o ∧
    ReweightedSubgraph n o.G o.H ∧ (o.H.length : ℝ) ≤ sizeBudget B n m eps ∧
    (o.work : ℝ) - firstWork ≤ updateBudget B m j eps

/-- Natural and real inputs use the same base in separate banks. Four
message cells follow, then the vertex-to-parent array. -/
def childInputCells (labels edges : ℕ) := 7+3*edges+labels

structure RegistersSupported (regs : List (Bool × ℕ)) (q : ArithmeticState) : Prop where
  natural : ∀ i, (false,i) ∉ regs → q.nr i = 0
  real : ∀ i, (true,i) ∉ regs → q.rr i = 0

def supplyRealParameter (r : ℕ) (x : ℝ) (s : InteractionState) : InteractionState :=
  {s with machine := {s.machine with rr := Function.update s.machine.rr r x}}

def contextAddress (bits context address : ℕ) : ℕ :=
  address * 2 ^ bits + context

theorem le_contextAddress (bits context address : ℕ) : address ≤ contextAddress bits context address := by
  have scale : 1 ≤ 2^bits := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc
    address = address*1 := by rw [Nat.mul_one]
    _ ≤ address*2^bits := Nat.mul_le_mul_left _ scale
    _ ≤ contextAddress bits context address := Nat.le_add_right _ _

def contextBankView {A : Type*} (bank : ℕ → A) (offset bits context : ℕ) : ℕ → A :=
  fun address => bank (contextAddress bits context (offset + address))

def childDataCell (address : ℕ) : ℕ := 2 * address + 1

def virtualState (s : ArithmeticState) (pc : ℕ) : ArithmeticState :=
  {pc := pc
   nr := fun i => s.nr (childReg i)
   rr := fun i => s.rr (childReg i)
   nm := fun i => s.nm (s.nr 16 + i)
   rm := fun i => s.rm (s.nr 16 + i)
   halted := s.halted}

section

variable {Slot State : Type*} [DecidableEq Slot]

def activeChildState (s : ArithmeticState) (pc : ℕ) : ArithmeticState :=
  {virtualState s pc with
    nm := fun i => contextBankView s.nm (s.nr 56) (s.nr 2) (s.nr 1) (childDataCell i)
    rm := fun i => contextBankView s.rm (s.nr 56) (s.nr 2) (s.nr 1) (childDataCell i)}

/-- Control cells and input arrays owned by the coordinator survive a
child instruction. Register 56 bounds the reserved physical prefix. -/
structure ChildRunFrame (s t : ArithmeticState) : Prop where
  control : ∀ j, (j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 30 ∨ j = 41 ∨ 56 ≤ j ∧ j < 64) → t.nr j = s.nr j
  cursor : ∃ records, t.nr 40 = s.nr 40+records*s.nr 41
  previousLog : ∀ i, 0 < s.nr 1 →
    contextAddress (s.nr 2) 0 (s.nr 56+8*i+5) < s.nr 40 →
    t.nm (contextAddress (s.nr 2) 0 (s.nr 56+8*i+5)) =
      s.nm (contextAddress (s.nr 2) 0 (s.nr 56+8*i+5))
  natCell : ∀ i < s.nr 56, t.nm i = s.nm i
  realCell : ∀ i < s.nr 56, t.rm i = s.rm i
  privateCell : ∀ ctx < 2^s.nr 2, ctx ≠ s.nr 1 → ∀ i,
    (ctx ≠ 0 ∨ ∀ k, i ≠ 8*k+5) →
    contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
    contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i

def ledgerLogAddress (b offset i : ℕ) : ℕ :=
  contextAddress b 0 (offset+8*i+5)

structure ChildLogConfigured (s : ArithmeticState) : Prop where
  active : 0 < s.nr 1
  stride : s.nr 41 = 8*2^s.nr 2
  cursor : ∃ i, s.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) i

def encodeLoggedStore (store : Bool × ℕ) : ℕ :=
  2*store.2+(if store.1 then 1 else 0)

def ChildLogSegment (s t : ArithmeticState) (log : List (Bool × ℕ)) : Prop :=
  ∃ first : ℕ,
    s.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) first ∧
      t.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) (first+log.length) ∧
      ∀ i : Fin log.length,
        t.nm (ledgerLogAddress (s.nr 2) (s.nr 56) (first+i.val)) = encodeLoggedStore log[i]

/-- The log need only remember where stores occurred. The packed
ledger already holds the previous contracted row at each index. -/
inductive ChildStoreTrace : ArithmeticState → List (Bool × ℕ) → ArithmeticState → Prop where
  | nil (s : ArithmeticState) : ChildStoreTrace s [] s
  | noStore {s u t : ArithmeticState} {log : List (Bool × ℕ)}
      (nat : u.nm = s.nm) (real : u.rm = s.rm) (rest : ChildStoreTrace u log t) :
      ChildStoreTrace s log t
  | natural {s u t : ArithmeticState} {log : List (Bool × ℕ)} (a v : ℕ)
      (nat : u.nm = Function.update s.nm a v) (real : u.rm = s.rm)
      (rest : ChildStoreTrace u log t) : ChildStoreTrace s ((false,a)::log) t
  | real {s u t : ArithmeticState} {log : List (Bool × ℕ)} (a : ℕ) (v : ℝ)
      (nat : u.nm = s.nm) (real : u.rm = Function.update s.rm a v)
      (rest : ChildStoreTrace u log t) : ChildStoreTrace s ((true,a)::log) t

structure ChildArray {α : Type*} (mem : ℕ → α) (base len : ℕ) (values : List α) : Prop where
  length_eq : len = values.length
  cells : ∀ i (hi : i < values.length), mem (base+i) = values[i]

/-- The two initial arrays and the current message are the same inputs that
the original child reads in its standalone execution. -/
structure ChildInputArrays (s : ArithmeticState) (n m : ℕ) (η : ℝ) (G : Graph)
    (msg : EncodedUpdate) : Prop where
  initN : ChildArray s.nm (s.nr 17) (s.nr 21) (initialNatInput n m G)
  initR : ChildArray s.rm (s.nr 18) (s.nr 22) (initialRealInput η G)
  updateN : ChildArray s.nm (s.nr 19) (s.nr 23) msg.1
  updateR : ChildArray s.rm (s.nr 20) (s.nr 24) msg.2
  reserved : ∀ j, 17 ≤ j → j ≤ 20 → s.nr j + s.nr (j+4) ≤ s.nr 56

/-- Pause a virtual child at an output. The ordinary step supplies the
snapshot and transcript, then rejects the empty placeholder message. -/
noncomputable def pausedYield (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (ω : ℕ → ℝ) (s : InteractionState) : InteractionState :=
  onlineStep P n m b T ε G dec (fun _ => ([], [])) ω s

end

def frameFields (work : ℕ) (G : Graph) : List ℕ :=
  work :: G.length :: G.flatMap (fun e => [e.id, e.u, e.v])

/-- The natural part of a live child transcript consists of completed
yield and update pairs. The random draws are recorded separately. -/
inductive RecordedUpdatePrefix : ℕ → List ℕ → Prop
  | empty : RecordedUpdatePrefix 0 []
  | insert (work : ℕ) (G : Graph) (id u v : ℕ) {k : ℕ} {tail : List ℕ} :
      RecordedUpdatePrefix k tail →
      RecordedUpdatePrefix (k+1) (frameFields work G ++ [0,id,u,v] ++ tail)
  | delete (work : ℕ) (G : Graph) (id : ℕ) {k : ℕ} {tail : List ℕ} :
      RecordedUpdatePrefix k tail →
      RecordedUpdatePrefix (k+1) (frameFields work G ++ [1,id] ++ tail)

structure ExpanderLoopInput where
  D : ℕ
  q : ℕ
  strength : ℕ
  n : ℕ
  m : ℕ
  T : ℕ
  eps : ℝ
  phi : ℝ
  rho : ℝ
  eta : ℝ
  confidence : ℝ
  graph : Graph
  strategy : Strategy
  budget : ResourceBounds

abbrev ExpanderLoopInput.slots (x : ExpanderLoopInput) := max 2 x.m

abbrev ExpanderLoopInput.program (x : ExpanderLoopInput) :=
  expanderCoordinatorProgram x.D x.q x.strength

abbrev ExpanderLoopInput.addresses (x : ExpanderLoopInput) :=
  expanderCoordinatorAddresses x.D x.q x.strength

abbrev ExpanderLoopInput.bits (x : ExpanderLoopInput) := capacityBits x.slots

abbrev ExpanderLoopInput.Tapes (x : ExpanderLoopInput) := Fin (x.slots + 1) → BucketTape

noncomputable def ExpanderLoopInput.step (x : ExpanderLoopInput) :
    InteractionState × x.Tapes → InteractionState × x.Tapes :=
  optionalSchedulerDraw (schedulerDrawStates x.program)
    (fun s r => onlineStep x.program x.n x.m 0 x.T x.eps x.graph true x.strategy (fun _ => r) s)
    (fun s => popActivationTape (schedulerActiveSlot x.slots s))

noncomputable def ExpanderLoopInput.run (x : ExpanderLoopInput) (tapes : x.Tapes) (tick : ℕ) :=
  (x.step^[tick]) (({G := x.graph} : InteractionState), tapes)

def ExpanderLoopInput.clean (x : ExpanderLoopInput) (tapes : x.Tapes) : Prop :=
  ∀ j, tapes ∉ expanderPhaseRestartFailure x.program x.n x.m x.T x.addresses.sampledChild
    x.addresses.publication x.addresses.resume x.strength x.eps x.eta x.confidence x.graph x.strategy j

structure ExpanderLoopPhase (x : ExpanderLoopInput) where
  birth : Graph
  slot : Fin (x.slots + 1)
  sampled : Bool
  childTick : ℕ
  callbackTick : ℕ
  prior : EncodedUpdate

def ExpanderLoopPhase.program {x : ExpanderLoopInput} (p : ExpanderLoopPhase x) : OnlineProgram :=
  if p.sampled then configurableAdditiveProgram 2000 2001 else exactStorageOnlineProgram

def ExpanderLoopPhase.entry {x : ExpanderLoopInput} (p : ExpanderLoopPhase x) : ℕ :=
  if p.sampled then x.addresses.sampledChild else x.addresses.exactChild

def ExpanderLoopPhase.callback {x : ExpanderLoopInput} (p : ExpanderLoopPhase x) : ℕ :=
  if p.sampled then x.addresses.sampledCallback else x.addresses.replay

noncomputable def ExpanderLoopPhase.response {x : ExpanderLoopInput}
    (p : ExpanderLoopPhase x) (tapes : x.Tapes) : Strategy :=
  expanderInducedStrategy x.slots x.addresses.publication x.addresses.publication x.addresses.resume x.program
    x.n x.m x.T x.eps x.graph x.strategy tapes p.slot

noncomputable def ExpanderLoopPhase.childStep {x : ExpanderLoopInput}
    (p : ExpanderLoopPhase x) (tapes : x.Tapes) :=
  onlineStep p.program x.n p.birth.length 0 p.birth.length x.eta p.birth true
    (p.response tapes) (tapes p.slot)

noncomputable def ExpanderLoopPhase.seed {x : ExpanderLoopInput} (p : ExpanderLoopPhase x) :=
  supplyRealParameter 2000 ((10000 * (x.strength * x.bits ^ 2) : ℕ) : ℝ)
    ({G := p.birth} : InteractionState)

noncomputable def ExpanderLoopPhase.child {x : ExpanderLoopInput}
    (p : ExpanderLoopPhase x) (tapes : x.Tapes) :=
  ((p.childStep tapes)^[p.childTick]) p.seed

noncomputable def ExpanderLoopPhase.paused {x : ExpanderLoopInput}
    (p : ExpanderLoopPhase x) (tapes : x.Tapes) :=
  pausedYield p.program x.n p.birth.length 0 p.birth.length x.eta p.birth true
    (tapes p.slot) (p.child tapes)

/-- The invariant at the public yield, with the exact child yield that
produced the buffer and its place in the coordinator's absolute trace. -/
structure ExpanderLoopReady (x : ExpanderLoopInput) (tapes : x.Tapes) (tick firstWork : ℕ)
    (p : ExpanderLoopPhase x) : Prop where
  pc : (x.run tapes tick).1.machine.pc = x.addresses.publication
  openState : (x.run tapes tick).1.done = false
  live : (x.run tapes tick).1.machine.halted = false
  valid : ValidGraph x.n (x.run tapes tick).1.G
  updates : (x.run tapes tick).1.G.length + (x.run tapes tick).1.outputs.length = x.graph.length
  first : (x.run tapes tick).1.outputs.head?.map Snapshot.work = some firstWork ∨
    (x.run tapes tick).1.outputs = [] ∧ firstWork = (x.run tapes tick).1.work + 1
  init : (firstWork : ℝ) ≤ initBudget x.budget x.n x.m x.eps
  previous : ∀ j o, (x.run tapes tick).1.outputs[j]? = some o →
    expanderPublishedFrame x.budget x.n x.m j firstWork x.eps x.phi x.rho x.eta o
  current : expanderPublishedFrame x.budget x.n x.m (x.run tapes tick).1.outputs.length firstWork
    x.eps x.phi x.rho x.eta
    ⟨(x.run tapes tick).1.G, readOutput (x.run tapes tick).1.machine, (x.run tapes tick).1.work + 1⟩
  birthValid : ValidGraph x.n p.birth
  birthUnit : UnweightedInput p.birth
  birthInputs : ExpanderInputs x.n x.phi x.rho p.birth
  birthCapacity : p.birth.length ≤ x.m
  birthObserved : p.sampled = true →
    expanderBirthData x.program x.n x.m x.T x.addresses.sampledChild x.eps x.graph x.strategy p.slot tapes =
      (true, initialNatInput x.n p.birth.length p.birth)
  childOpen : (p.child tapes).done = false
  childLive : (p.child tapes).machine.halted = false
  childYield : p.program[(p.child tapes).machine.pc]? = some .yield
  childGraph : (p.child tapes).G = (x.run tapes tick).1.G
  childDeletions : (p.child tapes).outputs.length + (p.child tapes).G.length = p.birth.length
  transcript : RecordedUpdatePrefix (p.child tapes).outputs.length (p.child tapes).history.1
  readPrefix : ∀ i < (p.paused tapes).history.2.2.length, tapes p.slot i = replayTape (p.paused tapes).history i
  callbackBefore : p.callbackTick ≤ tick
  callbackAddress : (x.run tapes p.callbackTick).1.machine.pc = p.callback
  callbackSlot : schedulerActiveSlot x.slots (x.run tapes p.callbackTick).1 = p.slot
  callbackCount : (expanderDeliveryTrace x.addresses.publication x.program x.n x.m x.T x.eps x.graph x.strategy tapes
    (tick + 1)).1.2 p.slot = childYieldCount (p.paused tapes).history
  readCount : (expanderDeliveryTrace x.addresses.publication x.program x.n x.m x.T x.eps x.graph x.strategy tapes
    tick).2 p.slot = (p.child tapes).history.2.2.length
  unread : (x.run tapes tick).2 p.slot = fun i => tapes p.slot ((p.child tapes).history.2.2.length + i)
  slot : (x.run tapes tick).1.machine.nr 1 = p.slot.val
  activeSlot : 0 < p.slot.val
  bits : (x.run tapes tick).1.machine.nr 2 = x.bits
  capacity : (x.run tapes tick).1.machine.nr 61 = p.birth.length
  labels : (x.run tapes tick).1.machine.nr 62 = x.n
  input : ChildInputArrays (x.run tapes tick).1.machine x.n p.birth.length x.eta p.birth p.prior
  inputOutside : ∀ j, 17 ≤ j → j ≤ 20 → 3 * p.birth.length < (x.run tapes tick).1.machine.nr j
  inputSep : (x.run tapes tick).1.machine.nr 17 + (x.run tapes tick).1.machine.nr 21 ≤
    (x.run tapes tick).1.machine.nr 19
  outputSep : 3 * p.birth.length < (x.run tapes tick).1.machine.nr 19
  room : (x.run tapes tick).1.machine.nr 19 + 2 ≤ (x.run tapes tick).1.machine.nr 56
  saved : (x.run tapes tick).1.machine.nr 54 =
    schedulerChildEntry p.entry p.program ((p.child tapes).machine.pc + 1)
  savedMember : (x.run tapes tick).1.machine.nr 54 ∈ expanderCoordinatorTargets x.D x.q x.strength
  virtual : activeChildState (x.run tapes tick).1.machine ((p.child tapes).machine.pc + 1) =
    (p.paused tapes).machine
  outputCells : ∀ i ≤ 3 * p.birth.length,
    (x.run tapes tick).1.machine.nm i = (p.child tapes).machine.nm i ∧
    (x.run tapes tick).1.machine.rm i = (p.child tapes).machine.rm i

/-- The state after a real publication has either certified the result
or accepted the single deletion that must be forwarded to the child. -/
structure ExpanderLoopDeletion (x : ExpanderLoopInput) (tapes : x.Tapes)
    (tick firstWork id : ℕ) : Prop where
  openState : (x.run tapes (tick + 1)).1.done = false
  message : (x.run tapes (tick + 1)).1.message = ([1, id], [])
  accepted : deliver x.n x.m 0 true (x.run tapes tick).1.G ([1, id], []) =
    some (x.run tapes (tick + 1)).1.G
  valid : ValidGraph x.n (x.run tapes (tick + 1)).1.G
  size : (x.run tapes (tick + 1)).1.G.length + 1 = (x.run tapes tick).1.G.length
  inputs : ExpanderInputs x.n x.phi x.rho (x.run tapes (tick + 1)).1.G
  history : ∀ j o, (x.run tapes (tick + 1)).1.outputs[j]? = some o →
    expanderPublishedFrame x.budget x.n x.m j firstWork x.eps x.phi x.rho x.eta o
  first : (x.run tapes (tick + 1)).1.outputs.head?.map Snapshot.work = some firstWork
  machine : (x.run tapes (tick + 1)).1.machine =
    {(x.run tapes tick).1.machine with pc := (x.run tapes tick).1.machine.pc + 1}
  unread : (x.run tapes (tick + 1)).2 = (x.run tapes tick).2
  draws : (x.run tapes (tick + 1)).1.history.2.2 = (x.run tapes tick).1.history.2.2
  output : (x.run tapes (tick + 1)).1.outputs =
    (x.run tapes tick).1.outputs ++
      [⟨(x.run tapes tick).1.G, readOutput (x.run tapes tick).1.machine, (x.run tapes tick).1.work + 1⟩]

structure ExpanderLifetimeClock (scale virtualStart publicStart virtualNow publicNow : ℕ) : Prop where
  virtualOrder : virtualStart ≤ virtualNow
  publicOrder : publicStart ≤ publicNow
  charge : publicNow - publicStart ≤ scale * (virtualNow - virtualStart)

abbrev ExpanderLoopInput.childStrength (x : ExpanderLoopInput) := x.strength * x.bits ^ 2

noncomputable def ExpanderLoopInput.childBudget (x : ExpanderLoopInput) :=
  sampledTransferBounds x.childStrength ((x.bits : ℝ) * x.confidence)

/-- A particular next private checkpoint and the compiler log used to
publish it, or to export its live graph if the phase retires. -/
structure ExpanderLoopActivation (x : ExpanderLoopInput) (tapes : x.Tapes)
    (tick id : ℕ) (p q : ExpanderLoopPhase x) (mountedAt : ℕ)
    (stores : List (Bool × ℕ)) : Prop where
  birth : q.birth = p.birth
  slot : q.slot = p.slot
  mode : q.sampled = p.sampled
  message : q.prior = ([1, id], [])
  earlier : tick + 1 ≤ mountedAt
  activation : mountedAt ≤ q.callbackTick
  childProgress : p.childTick < q.childTick
  childOutput : (q.child tapes).outputs.length = (p.child tapes).outputs.length + 1
  childDone : (q.child tapes).done = false
  childLive : (q.child tapes).machine.halted = false
  childYield : q.program[(q.child tapes).machine.pc]? = some .yield
  childGraph : (q.child tapes).G = (x.run tapes (tick + 1)).1.G
  transcript : RecordedUpdatePrefix (q.child tapes).outputs.length (q.child tapes).history.1
  pc : (x.run tapes q.callbackTick).1.machine.pc = q.callback
  openState : (x.run tapes q.callbackTick).1.done = false
  live : (x.run tapes q.callbackTick).1.machine.halted = false
  graph : (x.run tapes q.callbackTick).1.G = (x.run tapes (tick + 1)).1.G
  outputs : (x.run tapes q.callbackTick).1.outputs = (x.run tapes (tick + 1)).1.outputs
  saved : (x.run tapes q.callbackTick).1.machine.nr 54 =
    schedulerChildEntry q.entry q.program ((q.child tapes).machine.pc + 1)
  view : activeChildState (x.run tapes q.callbackTick).1.machine ((q.child tapes).machine.pc + 1) =
    (q.paused tapes).machine
  runFrame : ChildRunFrame (x.run tapes mountedAt).1.machine (x.run tapes q.callbackTick).1.machine
  log : ChildLogSegment (x.run tapes mountedAt).1.machine (x.run tapes q.callbackTick).1.machine stores
  configured : ChildLogConfigured (x.run tapes mountedAt).1.machine
  logZero : (x.run tapes mountedAt).1.machine.nr 40 =
    ledgerLogAddress ((x.run tapes mountedAt).1.machine.nr 2) ((x.run tapes mountedAt).1.machine.nr 56) 0
  storeTrace : ChildStoreTrace (p.childStep tapes (p.child tapes)).machine stores (q.child tapes).machine
  natPrefix : ∀ i < (x.run tapes tick).1.machine.nr 19,
    (x.run tapes mountedAt).1.machine.nm i = (x.run tapes tick).1.machine.nm i
  realPrefix : (x.run tapes mountedAt).1.machine.rm = (x.run tapes tick).1.machine.rm
  registers : ∀ j ∈ ([1, 2, 17, 18, 19, 20, 21, 22, 56, 57, 60, 61, 62] : List ℕ),
    (x.run tapes mountedAt).1.machine.nr j = (x.run tapes tick).1.machine.nr j
  flag : (x.run tapes q.callbackTick).1.machine.nr 63 = 1
  remaining : (x.run tapes q.callbackTick).2 = Function.update (x.run tapes tick).2 p.slot
    (fun i => tapes p.slot ((q.child tapes).history.2.2.length + i))
  storeCount : stores.length ≤ q.childTick - (p.childTick + 1)
  work : (x.run tapes q.callbackTick).1.work = (x.run tapes (tick + 1)).1.work +
    (q.callbackTick - (tick + 1))
  childInput : ChildInputArrays (x.run tapes q.callbackTick).1.machine x.n q.birth.length x.eta q.birth q.prior
  preDraws : (x.run tapes mountedAt).1.history.2.2 = (x.run tapes (tick + 1)).1.history.2.2
  drawBalance : (x.run tapes q.callbackTick).1.history.2.2.length + (p.child tapes).history.2.2.length =
    (x.run tapes mountedAt).1.history.2.2.length + (q.child tapes).history.2.2.length
  owned : ∀ i, mountedAt ≤ i → i < q.callbackTick →
    (x.run tapes i).1 ∈ schedulerDrawStates x.program → schedulerActiveSlot x.slots (x.run tapes i).1 = q.slot
  cost : q.callbackTick - (tick + 1) ≤
    1 + ((8 * x.bits + 25) + 8) + (2 * (expanderCoordinatorTargets x.D x.q x.strength).length + 3) +
      (q.childTick - (p.childTick + 1)) * (4 * x.bits + 18) + 2
  high : ∀ i ≥ (x.run tapes tick).1.machine.nr 56,
    (x.run tapes mountedAt).1.machine.nm i = (x.run tapes tick).1.machine.nm i
  localMessage : (q.child tapes).message = q.prior

noncomputable def ExpanderLoopPhase.trace {x : ExpanderLoopInput}
    (p : ExpanderLoopPhase x) (tapes : x.Tapes) (tick : ℕ) :=
  expanderDeliveryTrace x.addresses.publication x.program x.n x.m x.T x.eps x.graph x.strategy tapes tick

/-- The remaining observations for a continued publication. The
accepted deletion and the VM/replay lemmas supply all the other fields
of the next loop checkpoint. -/
structure ExpanderContinuedObservations (x : ExpanderLoopInput) (tapes : x.Tapes)
    (finish firstWork : ℕ) (q : ExpanderLoopPhase x) : Prop where
  frame : expanderPublishedFrame x.budget x.n x.m (x.run tapes finish).1.outputs.length firstWork
    x.eps x.phi x.rho x.eta
    ⟨(x.run tapes finish).1.G, readOutput (x.run tapes finish).1.machine, (x.run tapes finish).1.work + 1⟩
  arrays : ChildInputArrays (x.run tapes finish).1.machine x.n q.birth.length x.eta q.birth q.prior
  draws : (q.trace tapes finish).2 q.slot = (q.child tapes).history.2.2.length

/-- Dispatch keeps the virtual checkpoint and the store-log words.
Only the coordinator's live-edge counter and scratch registers change. -/
structure ExpanderLoopDecision (x : ExpanderLoopInput) (before after : InteractionState)
    (ticks : ℕ) (retire : Prop) : Prop where
  replay : ¬ retire → after.machine.pc = x.addresses.replay
  scan : retire → after.machine.pc = x.addresses.restartScan
  state : after = {before with machine := after.machine, work := before.work + ticks}
  live : after.machine.halted = false
  nat : after.machine.nm = before.machine.nm
  real : after.machine.rm = before.machine.rm
  registers : ∀ j, j ≠ 8 → j ≠ 9 → j ≠ 60 → after.machine.nr j = before.machine.nr j
  view : ∀ pc, activeChildState after.machine pc = activeChildState before.machine pc
  retirementCount : retire → after.machine.nr 60 = before.G.length
  keptCount : before.machine.nr 63 = 1 → before.machine.pc = x.addresses.sampledCallback →
    expanderCoordinatorClippedTarget x.D x.q x.strength < before.machine.nr 54 →
    after.machine.nr 60 = before.G.length

def ExpanderLoopPhase.retires {x : ExpanderLoopInput} (p : ExpanderLoopPhase x)
    (s : InteractionState) : Prop :=
  p.sampled = true ∧ expanderCoordinatorClippedTarget x.D x.q x.strength < s.machine.nr 54 ∧
    2 * s.G.length < p.birth.length

/-- The physical publication produced by a continuing activation.
Its accuracy, work charge and observable monitor fields are attached
separately from the execution of the replay instructions. -/
structure ExpanderLoopReplayed (x : ExpanderLoopInput) (tapes : x.Tapes)
    (tick replayStart finish : ℕ) (q : ExpanderLoopPhase x) : Prop where
  afterReplay : replayStart ≤ finish
  pc : (x.run tapes finish).1.machine.pc = x.addresses.publication
  live : (x.run tapes finish).1.machine.halted = false
  opened : (x.run tapes finish).1.done = false
  graph : (x.run tapes finish).1.G = (x.run tapes (tick + 1)).1.G
  outputs : (x.run tapes finish).1.outputs = (x.run tapes (tick + 1)).1.outputs
  output : readOutput (x.run tapes finish).1.machine = readOutput (q.child tapes).machine
  cells : ∀ i ≤ 3 * q.birth.length,
    (x.run tapes finish).1.machine.nm i = (q.child tapes).machine.nm i ∧
    (x.run tapes finish).1.machine.rm i = (q.child tapes).machine.rm i
  virtual : activeChildState (x.run tapes finish).1.machine ((q.child tapes).machine.pc + 1) =
    (q.paused tapes).machine
  fields : ∀ j, j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 30 ∨ j = 41 ∨ j = 54 ∨ 56 ≤ j ∧ j < 64 →
    (x.run tapes finish).1.machine.nr j = (x.run tapes replayStart).1.machine.nr j
  tapesAfter : (x.run tapes finish).2 = (x.run tapes replayStart).2
  drawsAfter : (x.run tapes finish).1.history.2.2 = (x.run tapes replayStart).1.history.2.2
  outside : ∀ i > 3 * q.birth.length,
    (x.run tapes finish).1.machine.nm i = (x.run tapes replayStart).1.machine.nm i ∧
    (x.run tapes finish).1.machine.rm i = (x.run tapes replayStart).1.machine.rm i
  range : ∀ i, replayStart ≤ i → i < finish → (x.run tapes i).1.machine.pc < x.addresses.publication + 1
  work : (x.run tapes finish).1.work = (x.run tapes replayStart).1.work + (finish - replayStart)
  cost : ∃ logged ≤ q.childTick, finish - replayStart ≤ (4 * x.bits + 16) +
    (1 + logged * (26 + (x.bits + 2) * (11 + 4 * (x.bits + 2)) + 4 * x.bits))

/-- Facts that connect a phased execution to the reusable RAM passages.
The construction must provide these separately for the initial birth,
a continuing snapshot, and a replacement birth. -/
structure ExpanderLoopObligations (x : ExpanderLoopInput) (tapes : x.Tapes)
    (invariant : ℕ → ℕ → ExpanderLoopPhase x → Prop) : Prop where
  initial : ∃ tick firstWork p, ExpanderLoopReady x tapes tick firstWork p ∧ invariant tick firstWork p
  liveCounter : ∀ {tick firstWork id p q mountedAt stores},
    ExpanderLoopReady x tapes tick firstWork p →
    invariant tick firstWork p →
    ExpanderLoopDeletion x tapes tick firstWork id →
    ExpanderLoopActivation x tapes tick id p q mountedAt stores →
    q.sampled = true →
    expanderCoordinatorClippedTarget x.D x.q x.strength < (x.run tapes q.callbackTick).1.machine.nr 54 →
    (x.run tapes q.callbackTick).1.machine.nr 60 = (x.run tapes tick).1.G.length
  continued : ∀ {tick firstWork id p q mountedAt stores dispatchTicks finish},
    ExpanderLoopReady x tapes tick firstWork p →
    invariant tick firstWork p →
    ExpanderLoopDeletion x tapes tick firstWork id →
    ExpanderLoopActivation x tapes tick id p q mountedAt stores →
    ExpanderLoopDecision x (x.run tapes q.callbackTick).1 (x.run tapes (q.callbackTick + dispatchTicks)).1 dispatchTicks
      (q.retires (x.run tapes q.callbackTick).1) →
    ¬ q.retires (x.run tapes q.callbackTick).1 →
    ExpanderLoopReplayed x tapes tick (q.callbackTick + dispatchTicks) finish q →
    dispatchTicks ≤ 10 →
    finish - (q.callbackTick + dispatchTicks) ≤ (4 * x.bits + 16) +
      (1 + stores.length * (26 + (x.bits + 2) * (11 + 4 * (x.bits + 2)) + 4 * x.bits)) →
    ExpanderContinuedObservations x tapes finish firstWork q ∧ invariant finish firstWork q
  replacement : ∀ {tick firstWork id p q mountedAt stores dispatchTicks},
    ExpanderLoopReady x tapes tick firstWork p →
    invariant tick firstWork p →
    ExpanderLoopDeletion x tapes tick firstWork id →
    ExpanderLoopActivation x tapes tick id p q mountedAt stores →
    ExpanderLoopDecision x (x.run tapes q.callbackTick).1 (x.run tapes (q.callbackTick + dispatchTicks)).1 dispatchTicks
      (q.retires (x.run tapes q.callbackTick).1) →
    (x.run tapes (q.callbackTick + dispatchTicks)).2 = (x.run tapes q.callbackTick).2 →
    dispatchTicks ≤ 10 →
    q.retires (x.run tapes q.callbackTick).1 →
    ∃ finish next, q.callbackTick + dispatchTicks ≤ finish ∧
      (x.run tapes finish).1.G = (x.run tapes (tick + 1)).1.G ∧
      ExpanderLoopReady x tapes finish firstWork next ∧ invariant finish firstWork next

/-- Both the initial input load and a replacement birth enter a child
with the same virtual state, empty output buffer and untouched tape. -/
structure ExpanderLoopFresh (x : ExpanderLoopInput) (tapes : x.Tapes) (start : ℕ)
    (p : ExpanderLoopPhase x) : Prop where
  pc : (x.run tapes start).1.machine.pc = p.entry
  opened : (x.run tapes start).1.done = false
  live : (x.run tapes start).1.machine.halted = false
  graph : (x.run tapes start).1.G = p.birth
  valid : ValidGraph x.n p.birth
  unit : UnweightedInput p.birth
  capacity : p.birth.length ≤ x.m
  observed : p.sampled = true →
    expanderBirthData x.program x.n x.m x.T x.addresses.sampledChild x.eps x.graph x.strategy p.slot tapes =
      (true, initialNatInput x.n p.birth.length p.birth)
  view : activeChildState (x.run tapes start).1.machine 0 = p.seed.machine
  arrays : ChildInputArrays (x.run tapes start).1.machine x.n p.birth.length x.eta p.birth ([], [])
  slot : schedulerActiveSlot x.slots (x.run tapes start).1 = p.slot
  slotFit : (x.run tapes start).1.machine.nr 1 < 2 ^ (x.run tapes start).1.machine.nr 2
  unread : (x.run tapes start).2 p.slot = tapes p.slot
  log : ChildLogConfigured (x.run tapes start).1.machine
  zeroLog : (x.run tapes start).1.machine.nr 40 =
    ledgerLogAddress ((x.run tapes start).1.machine.nr 2) ((x.run tapes start).1.machine.nr 56) 0
  flag : (x.run tapes start).1.machine.nr 63 = 0
  localCapacity : (x.run tapes start).1.machine.nr 61 = p.birth.length
  bits : (x.run tapes start).1.machine.nr 2 = x.bits
  room : 3 * p.birth.length < (x.run tapes start).1.machine.nr 56
  slotReg : (x.run tapes start).1.machine.nr 1 = p.slot.val
  slotPositive : 0 < p.slot.val
  labels : (x.run tapes start).1.machine.nr 62 = x.n
  liveCount : (x.run tapes start).1.machine.nr 60 = p.birth.length
  inputSep : (x.run tapes start).1.machine.nr 17 + (x.run tapes start).1.machine.nr 21 ≤
    (x.run tapes start).1.machine.nr 19
  outputRoom : (x.run tapes start).1.machine.nr 19 + 2 ≤ (x.run tapes start).1.machine.nr 56
  inputOutside : ∀ j, 17 ≤ j → j ≤ 20 → 3 * p.birth.length < (x.run tapes start).1.machine.nr j
  emptyReads : (p.trace tapes start).2 p.slot = 0
  emptyPublications : (p.trace tapes start).1.2 p.slot = 0
  zeros : ∀ i ≤ 3 * p.birth.length,
    (x.run tapes start).1.machine.nm i = 0 ∧ (x.run tapes start).1.machine.rm i = 0

/-- The first publication starts a lifetime with an empty local prefix.
The entry and virtual time are retained to initialize the work clock. -/
structure ExpanderFreshPassageData {x : ExpanderLoopInput} (tapes : x.Tapes)
    (start finish : ℕ) (p next : ExpanderLoopPhase x) : Prop where
  birth : next.birth = p.birth
  slot : next.slot = p.slot
  sampled : next.sampled = p.sampled
  prior : next.prior = p.prior
  time : start ≤ finish
  graph : (x.run tapes finish).1.G = p.birth
  childOutputs : (next.child tapes).outputs = []
  childWork : (next.child tapes).work = next.childTick
  outputs : (x.run tapes finish).1.outputs = (x.run tapes start).1.outputs
  work : (x.run tapes finish).1.work = (x.run tapes start).1.work + (finish-start)
  cost : finish-start+1 ≤ 103 * (x.bits+2)^2 * (next.childTick+1)
  control : ∀ j, j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 24 ∨ 56 ≤ j ∧ j ≤ 62 →
    (x.run tapes finish).1.machine.nr j = (x.run tapes start).1.machine.nr j
  memory : ∀ i, 3 * p.birth.length < i → i < ((x.run tapes start).1.machine.nr 56) →
    (x.run tapes finish).1.machine.nm i = (x.run tapes start).1.machine.nm i ∧
    (x.run tapes finish).1.machine.rm i = (x.run tapes start).1.machine.rm i
  banks : ∀ slot : Fin (x.slots+1), p.slot.val < slot.val →
    contextBankView (x.run tapes start).1.machine.nm ((x.run tapes start).1.machine.nr 56)
      ((x.run tapes start).1.machine.nr 2) slot.val = (fun _ => 0) →
    contextBankView (x.run tapes start).1.machine.rm ((x.run tapes start).1.machine.nr 56)
      ((x.run tapes start).1.machine.nr 2) slot.val = (fun _ => 0) →
    contextBankView (x.run tapes finish).1.machine.nm ((x.run tapes finish).1.machine.nr 56)
      ((x.run tapes finish).1.machine.nr 2) slot.val = (fun _ => 0) ∧
    contextBankView (x.run tapes finish).1.machine.rm ((x.run tapes finish).1.machine.nr 56)
      ((x.run tapes finish).1.machine.nr 2) slot.val = (fun _ => 0)
  otherTape : ∀ slot : Fin (x.slots+1), slot ≠ p.slot → (x.run tapes finish).2 slot = (x.run tapes start).2 slot
  reads : ∀ i, start ≤ i → i < finish → (x.run tapes i).1 ∈ schedulerDrawStates x.program →
    schedulerActiveSlot x.slots (x.run tapes i).1 = p.slot

structure ExpanderBootHeader {x : ExpanderLoopInput} (tapes : x.Tapes) (tick : ℕ) : Prop where
  floor : (x.run tapes tick).1.machine.nr 56 = 3*x.m+2+childInputCells x.n x.m
  location : (x.run tapes tick).1.machine.nr 57 = 3*x.m+1
  coefficient : (x.run tapes tick).1.machine.rm ((x.run tapes tick).1.machine.nr 57) =
    ((10000*x.childStrength : ℕ) : ℝ)
  high : ∀ i ≥ (x.run tapes tick).1.machine.nr 56,
    (x.run tapes tick).1.machine.nm i = 0 ∧ (x.run tapes tick).1.machine.rm i = 0
  quiet : (x.run tapes tick).1.history.2.2 = []

/-- The first publication, with its empty prefix and the parameters
used by the fixed boot and first child activation. -/
structure ExpanderLoopInitialData {x : ExpanderLoopInput} (tapes : x.Tapes)
    (tick firstWork : ℕ) (p : ExpanderLoopPhase x) : Prop where
  birth : p.birth = x.graph
  slot : p.slot.val = 1
  sampled : p.sampled = decide (x.n < p.birth.length)
  publishedPrefix : (x.run tapes tick).1.outputs = []
  work : firstWork = (x.run tapes tick).1.work + 1
  childOutputs : (p.child tapes).outputs = []
  childWork : (p.child tapes).work = p.childTick
  retained : (x.run tapes tick).1.G = p.birth
  entry : ∃ start seed, ExpanderLoopFresh x tapes start seed ∧ ExpanderBootHeader tapes start ∧
    ExpanderFreshPassageData tapes start tick seed p

/-- A future slot is untouched before its birth. The three counters
serve different purposes: first-entry observation, reply index, and
random tape position. -/
structure ExpanderUnusedSlot {x : ExpanderLoopInput} (p : ExpanderLoopPhase x)
    (tapes : x.Tapes) (tick : ℕ) (slot : Fin (x.slots + 1)) : Prop where
  noBirth : ∀ i < tick, (x.run tapes i).1.machine.pc = x.addresses.sampledChild →
    schedulerActiveSlot x.slots (x.run tapes i).1 ≠ slot
  noPublications : (p.trace tapes tick).1.2 slot = 0
  noDraws : (p.trace tapes tick).2 slot = 0
  tape : (x.run tapes tick).2 slot = tapes slot
  nat : contextBankView (x.run tapes tick).1.machine.nm ((x.run tapes tick).1.machine.nr 56)
    ((x.run tapes tick).1.machine.nr 2) slot.val = (fun _ => 0)
  real : contextBankView (x.run tapes tick).1.machine.rm ((x.run tapes tick).1.machine.nr 56)
    ((x.run tapes tick).1.machine.nr 2) slot.val = (fun _ => 0)

/-- The coordinator's protected state at a public yield. Internal sample
state lives in a slot bank, while the arrays and coefficient stay in
the shared input region. -/
structure ExpanderLoopMachineCheckpoint {x : ExpanderLoopInput} (tapes : x.Tapes)
    (tick : ℕ) (p : ExpanderLoopPhase x) : Prop where
  selected : p.sampled = decide (x.n < p.birth.length)
  written : p.birth.Sublist x.graph
  clippedCount : p.sampled = true →
    budgetSamplingRate x.childStrength p.birth.length x.eta (initialMaxDegree x.n p.birth) ≠ 1 →
    (x.run tapes tick).1.machine.nr 60 = (x.run tapes tick).1.G.length
  retained : (x.run tapes tick).1.G.Sublist p.birth
  slotAtMost : 2 ^ (p.slot.val - 1) * p.birth.length ≤ max 2 x.m
  location : (x.run tapes tick).1.machine.nr 57 = 3 * x.m + 1
  floor : (x.run tapes tick).1.machine.nr 56 = 3 * x.m + 2 + childInputCells x.n x.m
  coefficient : (x.run tapes tick).1.machine.rm ((x.run tapes tick).1.machine.nr 57) =
    ((10000 * x.childStrength : ℕ) : ℝ)
  unused : ∀ slot : Fin (x.slots+1), p.slot.val < slot.val → ExpanderUnusedSlot p tapes tick slot
  supported : RegistersSupported expanderRestartRegisters (activeChildState (x.run tapes tick).1.machine 0)

/-- The work within a birth is charged by its cumulative virtual work.
Closing the birth records one completed lifetime; it does not charge
each intermediate snapshot a second time. -/
structure ExpanderLoopLedger
    (n initial updates firstWork currentWork currentBirth currentUpdates : ℕ)
    (perUpdate perInit perRestart : ℝ) where
  closedUpdates : List ℕ
  replacements : List ℕ
  continuedWork : ℝ
  replacementWork : ℝ
  coordinatorWork : ℝ
  balance : (currentWork : ℝ) - firstWork ≤ continuedWork + replacementWork + coordinatorWork
  current : currentBirth = (initial :: replacements).getLast (by simp)
  liveBound : initial - currentBirth ≤ updates
  counted : closedUpdates.sum + currentUpdates = updates
  birthsCount : closedUpdates.length = replacements.length
  paid : closedUpdates.length ≤ closedUpdates.sum
  positive : (initial :: replacements).IsChain fun a _ => 0 < a
  dense : (initial :: replacements).IsChain fun a _ => n ≤ a
  halved : (initial :: replacements).IsChain fun a b => 2 * b ≤ a
  continuations : continuedWork ≤ perUpdate * (((closedUpdates.map (· + 1)).sum : ℕ) + currentUpdates + 1)
  initializations : replacementWork ≤ perInit * ((replacements.map fun birth => n + birth + 1).sum : ℝ)
  restarts : coordinatorWork ≤ perRestart * ((initial - currentBirth : ℕ) : ℝ)

/-- One fixed initial virtual snapshot is used for all the work charges
of a birth. Choosing it once makes subtraction of the starting work
valid at every later checkpoint. -/
structure ExpanderVirtualBudget {x : ExpanderLoopInput} (p : ExpanderLoopPhase x)
    (tapes : x.Tapes) (firstTicks : ℕ) : Prop where
  initial : let q := {p with childTick := firstTicks}
    (((q.child tapes).work + 1 : ℕ) : ℝ) ≤
      max ((11 + 22 * p.birth.length : ℕ) : ℝ) (initBudget x.childBudget x.n p.birth.length x.eta)
  continued : ∀ k, let q := {p with childTick := k}
    let q0 := {p with childTick := firstTicks}
    (q.child tapes).done = false → (q.child tapes).machine.halted = false →
    q.program[(q.child tapes).machine.pc]? = some .yield →
    (((q.child tapes).work + 1 : ℕ) : ℝ) - (((q0.child tapes).work + 1 : ℕ) : ℝ) ≤
      max ((27 * (q.child tapes).outputs.length : ℕ) : ℝ)
        (updateBudget x.childBudget p.birth.length (q.child tapes).outputs.length x.eta)

/-- The three rates bound ordinary child work, replacement startup, and
the coordinator's restart instructions. They are fixed across the run. -/
structure ExpanderLoopRates (x : ExpanderLoopInput) : Type where
  scale : ℕ
  update : ℝ
  init : ℝ
  restart : ℝ
  updatePos : 0 ≤ update
  initPos : 0 ≤ init
  restartPos : 0 ≤ restart
  childScale : (103 + (2 * (expanderCoordinatorTargets x.D x.q x.strength).length + 3)) *
    (x.bits + 2) ^ 2 ≤ scale
  childUpdate : ∀ birth ≤ x.m, ∀ age,
    (scale : ℝ) * max ((27 * age : ℕ) : ℝ) (updateBudget x.childBudget birth age x.eta) ≤
      update * ((age : ℝ) + 1)
  childInit : ∀ birth ≤ x.m,
    (103 * ((x.bits : ℝ) + 2) ^ 2) *
      (max ((11 + 22 * birth : ℕ) : ℝ) (initBudget x.childBudget x.n birth x.eta) +
        max 0 (updateBudget x.childBudget birth 0 x.eta)) ≤ init * ((x.n + birth + 1 : ℕ) : ℝ)
  scan : ∀ birth live : ℕ, 0 < birth → 2 * live < birth →
    ((((29 * birth + 15) * (4 * x.bits + 18) + 2) +
      (21 * live + 8 * x.bits + 48) +
      (5 * (3 * live + 1) + 13) +
      expanderRestartRegisters.length * (4 * x.bits + 11) +
      (2 * (4 * x.bits + 6) + 10) + 10 : ℕ) : ℝ) ≤ restart * ((birth - live : ℕ) : ℝ)
  publishedPrefix : ∀ age : ℕ, (2 * update + 4 * init + restart) * ((age : ℝ) + 1) ≤
    updateBudget x.budget x.m age x.eps
  sampledSize : ∀ birth ≤ x.m, sizeBudget x.childBudget x.n birth x.eta ≤ sizeBudget x.budget x.n x.m x.eps
  exactSize : (x.n : ℝ) ≤ sizeBudget x.budget x.n x.m x.eps

/-- Split the age charges into completed lifetimes and the still-active
one. This is the information retained at each public yield. -/
structure ExpanderActiveLifetime {x : ExpanderLoopInput} (r : ExpanderLoopRates x)
    (tapes : x.Tapes) (tick firstWork : ℕ) (p : ExpanderLoopPhase x) where
  virtualStart : ℕ
  physicalStart : ℕ
  closedWork : ℝ
  clock : ExpanderLifetimeClock r.scale (virtualStart + 1) physicalStart
    ((p.child tapes).work + 1) ((x.run tapes tick).1.work + 1)
  clockZero : ({p with childTick := virtualStart}.child tapes).work = virtualStart
  budget : ExpanderVirtualBudget p tapes virtualStart
  ledger : ExpanderLoopLedger x.n x.graph.length (x.run tapes tick).1.outputs.length firstWork
    ((x.run tapes tick).1.work + 1) p.birth.length (p.child tapes).outputs.length r.update r.init r.restart
  retired : closedWork ≤ r.update * (((ledger.closedUpdates.map (· + 1)).sum : ℕ) : ℝ)
  afterFirst : (physicalStart : ℝ) - firstWork ≤ closedWork + ledger.replacementWork + ledger.coordinatorWork

/-- Facts about the completed prefix and the current birth that need to
survive each physical publication. -/
structure ExpanderRunInvariant {x : ExpanderLoopInput} (r : ExpanderLoopRates x)
    (tapes : x.Tapes) (tick firstWork : ℕ) (p : ExpanderLoopPhase x) : Prop where
  state : ExpanderLoopMachineCheckpoint tapes tick p
  resources : Nonempty (ExpanderActiveLifetime r tapes tick firstWork p)

end AdaptiveRefresh.Main.Reduction


